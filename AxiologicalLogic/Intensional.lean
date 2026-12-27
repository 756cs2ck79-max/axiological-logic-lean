import AxiologicalLogic.MetaProperties
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Bounds.Basic

/-!
# Intensional models and best realization

Definition 2.10, Proposition 2.15, Proposition 2.16 and the general facts about intensional models
that the countermodels use.
-/

namespace AL

universe u v

section Intensional

variable {V : Type v} [LinearOrder V] {W : Type u} [Nonempty W]

/-- **Definition 2.10 (Intensional Models)** [def:intensional]: `M(W, a)`, with the interpretation
`I` of the variables and `g` of `𝔤`.  The paper takes `W` finite; the definition does not need
this, and the finiteness of `W` is a hypothesis below only where a proof uses it.  The operations
`nec`, `good`, `evil`, `neut` yield `W` or `∅`, see `intensional_nec` to `intensional_neut`. -/
def intensional (a : Set W → V) (I : ℕ → Set W) (g : Set W) : Model.{u} V where
  Prp := Set W
  neg S := Sᶜ
  or S T := S ∪ T
  nec S := {_w | S = Set.univ}
  good S := {_w | a Sᶜ < a S}
  evil S := {_w | a S < a Sᶜ}
  neut S := {_w | a S = a Sᶜ}
  I := I
  Iwit := g
  A := a
  W := Set.range fun w : W => {S : Set W | w ∈ S}
  nonempty := Set.range_nonempty _
  neg_mem := by rintro _ ⟨w, rfl⟩ S; rfl
  or_mem := by rintro _ ⟨w, rfl⟩ S T; rfl
  nec_mem := by
    rintro _ ⟨w, rfl⟩ S
    simp [Set.eq_univ_iff_forall]
  good_mem := by rintro _ ⟨w, rfl⟩ S; rfl
  evil_mem := by rintro _ ⟨w, rfl⟩ S; rfl
  neut_mem := by rintro _ ⟨w, rfl⟩ S; rfl

variable {a : Set W → V} {I : ℕ → Set W} {g : Set W} {φ ψ : Fml}

theorem intensional_nec (S : Set W) :
    (S = Set.univ → (intensional a I g).nec S = Set.univ) ∧
      (S ≠ Set.univ → (intensional a I g).nec S = (∅ : Set W)) :=
  ⟨fun h => Set.eq_univ_of_forall fun _ => h, fun h => Set.eq_empty_of_forall_notMem fun _ => h⟩

theorem intensional_good (S : Set W) :
    (a Sᶜ < a S → (intensional a I g).good S = Set.univ) ∧
      (¬ a Sᶜ < a S → (intensional a I g).good S = (∅ : Set W)) :=
  ⟨fun h => Set.eq_univ_of_forall fun _ => h, fun h => Set.eq_empty_of_forall_notMem fun _ => h⟩

theorem intensional_evil (S : Set W) :
    (a S < a Sᶜ → (intensional a I g).evil S = Set.univ) ∧
      (¬ a S < a Sᶜ → (intensional a I g).evil S = (∅ : Set W)) :=
  ⟨fun h => Set.eq_univ_of_forall fun _ => h, fun h => Set.eq_empty_of_forall_notMem fun _ => h⟩

theorem intensional_neut (S : Set W) :
    (a S = a Sᶜ → (intensional a I g).neut S = Set.univ) ∧
      (¬ a S = a Sᶜ → (intensional a I g).neut S = (∅ : Set W)) :=
  ⟨fun h => Set.eq_univ_of_forall fun _ => h, fun h => Set.eq_empty_of_forall_notMem fun _ => h⟩

/-- The world `ŵ = {S : w ∈ S}` of an intensional model. -/
def hat (a : Set W → V) (I : ℕ → Set W) (g : Set W) (w : W) : (intensional a I g).W :=
  ⟨{S : Set W | w ∈ S}, w, rfl⟩

/-- `⟦φ⟧` in an intensional model, as a set of worlds. -/
def dens (a : Set W → V) (I : ℕ → Set W) (g : Set W) (φ : Fml) : Set W :=
  (intensional a I g).den φ

@[simp] theorem dens_var (n : ℕ) : dens a I g (.var n) = I n := rfl
@[simp] theorem dens_wit : dens a I g 𝔤 = g := rfl
@[simp] theorem dens_neg : dens a I g (∼φ) = (dens a I g φ)ᶜ := rfl
@[simp] theorem dens_or : dens a I g (φ ⋎ ψ) = dens a I g φ ∪ dens a I g ψ := rfl
@[simp] theorem dens_and : dens a I g (φ ⋏ ψ) = dens a I g φ ∩ dens a I g ψ := by
  rw [Fml.and, dens_neg, dens_or, dens_neg, dens_neg, Set.compl_union, compl_compl, compl_compl]
@[simp] theorem dens_top : dens a I g ⊤' = Set.univ := by
  rw [Fml.top, dens_or, dens_neg, Set.union_compl_self]
@[simp] theorem dens_bot : dens a I g ⊥' = ∅ := by
  rw [Fml.bot, dens_neg, dens_top, Set.compl_univ]

/-- After Definition 2.10: `M, w ⊨ φ` iff `w ∈ ⟦φ⟧`. -/
theorem sat_hat (w : W) : (intensional a I g).Sat (hat a I g w) φ ↔ w ∈ dens a I g φ := Iff.rfl

theorem forall_worlds {P : (intensional a I g).W → Prop} :
    (∀ w, P w) ↔ ∀ w : W, P (hat a I g w) :=
  ⟨fun h _ => h _, by rintro h ⟨_, w, rfl⟩; exact h w⟩

theorem exists_worlds {P : (intensional a I g).W → Prop} :
    (∃ w, P w) ↔ ∃ w : W, P (hat a I g w) :=
  ⟨by rintro ⟨⟨_, w, rfl⟩, h⟩; exact ⟨w, h⟩, fun ⟨_, h⟩ => ⟨_, h⟩⟩

theorem valid_intensional : intensional a I g ⊨ φ ↔ dens a I g φ = Set.univ := by
  rw [Model.Valid, forall_worlds, Set.eq_univ_iff_forall]; rfl

theorem valid_box_imp_intensional :
    intensional a I g ⊨ □(φ ➝ ψ) ↔ dens a I g φ ⊆ dens a I g ψ := by
  rw [Model.valid_box_imp, forall_worlds]; rfl

theorem intensional_good_iff :
    (intensional a I g).Good φ ↔ a (dens a I g φ)ᶜ < a (dens a I g φ) := Model.good_iff
theorem intensional_evil_iff :
    (intensional a I g).Evil φ ↔ a (dens a I g φ) < a (dens a I g φ)ᶜ := Model.evil_iff
theorem intensional_neutral_iff :
    (intensional a I g).Neutral φ ↔ a (dens a I g φ) = a (dens a I g φ)ᶜ := Model.neutral_iff

/-- After Definition 2.10: every intensional model satisfies (DN). -/
theorem intensional_dn : (intensional a I g).DN := fun φ => by
  change a (dens a I g (∼(∼φ))) = a (dens a I g φ)
  rw [dens_neg, dens_neg, compl_compl]

/-- An intensional model satisfies Necessity Implies Goodness iff `a(∅) < a(W)`. -/
theorem intensional_nig_iff : (intensional a I g).NecImpGood ↔ a ∅ < a Set.univ := by
  constructor
  · intro h
    have := intensional_good_iff.1 (h ⊤' (Model.valid_box.2 Model.valid_top))
    rwa [dens_top, Set.compl_univ] at this
  · intro h φ hφ
    rw [intensional_good_iff, valid_intensional.1 (Model.valid_box.1 hφ), Set.compl_univ]
    exact h

/-- If `a` is monotone under inclusion, then `M(W, a)` satisfies (MV). -/
theorem intensional_mv (h : Monotone a) : (intensional a I g).MV := fun _ _ himp =>
  h (valid_box_imp_intensional.1 himp)

/-- The converse, if every set of worlds is expressed by some formula. -/
theorem intensional_mv_iff (hs : Function.Surjective (dens a I g)) :
    (intensional a I g).MV ↔ Monotone a := by
  refine ⟨fun h S T hST => ?_, intensional_mv⟩
  obtain ⟨φ, rfl⟩ := hs S
  obtain ⟨ψ, rfl⟩ := hs T
  exact h φ ψ (valid_box_imp_intensional.2 hST)

/-- For finite `W` there is an interpretation of the variables that expresses every set of
worlds. -/
theorem exists_expressive [Finite W] :
    ∃ I : ℕ → Set W, ∀ (a : Set W → V) (g : Set W), Function.Surjective (dens a I g) := by
  obtain ⟨I, hI⟩ := exists_surjective_nat (Set W)
  refine ⟨I, fun a g S => ?_⟩
  obtain ⟨n, hn⟩ := hI S
  exact ⟨.var n, hn⟩

theorem intensional_witContingent (h₁ : g.Nonempty) (h₂ : g ≠ Set.univ) :
    (intensional a I g).WitContingent := by
  refine ⟨exists_worlds.2 h₁, exists_worlds.2 ?_⟩
  by_contra h
  push Not at h
  exact h₂ (Set.eq_univ_of_forall h)

/-! ### Conditions 1 and 2 from (MV) and Necessity Implies Goodness -/

theorem _root_.AL.Model.MV.condition1 {M : Model.{u} V} (h : M.MV) : M.Condition1 := fun φ ψ =>
  Model.valid_good_imp_good.2 fun hg => h.good_of_imp hg fun w hw => by
    rw [Model.sat_and] at hw; rw [Model.sat_or]; exact Or.inl hw.1

theorem _root_.AL.Model.condition2_of_nig {M : Model.{u} V} (hDN : M.DN) (h : M.NecImpGood) :
    M.Condition2 := by
  refine ⟨⊤', ⊥', fun hv => ?_⟩
  have h₁ : M.Good (⊤' ⋎ ⊥') := h _ (Model.valid_box.2 fun w => Model.sat_or.2 (Or.inl Model.sat_top))
  have h₂ : M.Good (∼(⊤' ⋏ ⊥')) := h _ (Model.valid_box.2 fun w => by simp)
  exact hDN.not_good_and_good_neg ⟨Model.valid_good_imp_good.1 hv h₁, h₂⟩

/-! ### Intensional models whose good propositions are those true at one world -/

section IdealWorld

variable {w₀ : W} (h : ∀ S : Set W, a Sᶜ < a S ↔ w₀ ∈ S)
include h

theorem intensional_idealAt : (intensional a I g).IdealAt (hat a I g w₀) := fun φ => by
  rw [intensional_good_iff, h, sat_hat]

theorem intensional_hasIdeal : (intensional a I g).HasIdeal :=
  (intensional_idealAt h).hasIdeal intensional_dn

theorem intensional_no_neutral (S : Set W) : a S ≠ a Sᶜ := by
  by_cases hS : w₀ ∈ S
  · exact ((h S).2 hS).ne'
  · have := (h Sᶜ).2 hS
    rw [compl_compl] at this; exact this.ne

theorem intensional_intended (hmono : Monotone a) (h₁ : g.Nonempty) (h₂ : g ≠ Set.univ) :
    (intensional a I g).Intended :=
  Model.intended_iff.2 ⟨(intensional_hasIdeal h).nig, (intensional_hasIdeal h).dist,
    intensional_mv hmono, intensional_witContingent h₁ h₂⟩

/-- LPP holds if every good proposition has the greatest value. -/
theorem intensional_lpp (hpeak : ∀ S : Set W, w₀ ∈ S → ∀ T, a T ≤ a S) :
    (intensional a I g).LPP := by
  rw [Model.lpp_iff]
  intro φ
  constructor
  · intro hφ ψ _
    exact hpeak _ ((h _).1 (intensional_good_iff.1 hφ)) _
  · intro hp
    exact Model.good_iff.2 (Model.proposition_3_6
      (fun φ hn => intensional_no_neutral h _ (intensional_neutral_iff.1 hn)) hp)

end IdealWorld

/-! ### Best realization (Proposition 2.15) -/

open Classical in
/-- `a(S) = max {v(w) : w ∈ S}` for non-empty `S`, and `a(∅) = ⊥_V`. -/
noncomputable def best [Finite W] (v : W → V) (b : V) (S : Set W) : V :=
  if h : S.Nonempty then S.toFinite.toFinset.sup' (by simpa using h) v else b

variable [Finite W] {v : W → V} {b : V} {w₀ : W}

theorem best_empty : best v b (∅ : Set W) = b := by simp [best]

/-- `best` is what Proposition 2.15 says: the maximum of the values of the members of `S`. -/
theorem best_isGreatest {S : Set W} (h : S.Nonempty) : IsGreatest (v '' S) (best v b S) := by
  rw [best, dite_eq_left h]
  constructor
  · obtain ⟨w, hw, he⟩ := Finset.exists_mem_eq_sup' (s := S.toFinite.toFinset) (by simpa using h) v
    exact ⟨w, by simpa using hw, he.symm⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact Finset.le_sup' v (by simpa using hw)

theorem le_best {S : Set W} {w : W} (hw : w ∈ S) : v w ≤ best v b S :=
  (best_isGreatest ⟨w, hw⟩).2 ⟨w, hw, rfl⟩

/-- Proposition 2.15: `a` is monotone. -/
theorem best_mono (hb : ∀ w, b < v w) : Monotone (best v b) := fun S T hST => by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [best_empty]
    rcases T.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
    · rw [best_empty]
    · exact (hb w).le.trans (le_best hw)
  · obtain ⟨w, hw, he⟩ := (best_isGreatest (v := v) (b := b) hS).1
    rw [← he]; exact le_best (hST hw)

/-- The first step of the proof of Proposition 2.15. -/
theorem best_lt_iff (hmax : ∀ w, w ≠ w₀ → v w < v w₀) (hb : ∀ w, b < v w) (S : Set W) :
    best v b Sᶜ < best v b S ↔ w₀ ∈ S := by
  have key : ∀ T : Set W, w₀ ∈ T → best v b Tᶜ < best v b T := fun T hT => by
    refine lt_of_lt_of_le ?_ (le_best hT)
    rcases (Tᶜ).eq_empty_or_nonempty with he | hne
    · rw [he, best_empty]; exact hb w₀
    · obtain ⟨w, hw, he⟩ := (best_isGreatest (v := v) (b := b) hne).1
      rw [← he]
      exact hmax w fun h => hw (h ▸ hT)
  refine ⟨fun h => ?_, key S⟩
  by_contra hS
  have := key Sᶜ hS
  rw [compl_compl] at this
  exact lt_asymm h this

/-- Every good proposition has the greatest value `v(w*)`. -/
theorem best_peak (hmax : ∀ w, w ≠ w₀ → v w < v w₀) (hb : ∀ w, b < v w) {S : Set W} (hS : w₀ ∈ S)
    (T : Set W) : best v b T ≤ best v b S := by
  refine le_trans ?_ (le_best hS)
  rcases T.eq_empty_or_nonempty with rfl | hT
  · rw [best_empty]; exact (hb w₀).le
  · obtain ⟨w, _, he⟩ := (best_isGreatest (v := v) (b := b) hT).1
    rw [← he]
    by_cases hw : w = w₀
    · rw [hw]
    · exact (hmax w hw).le

/-- **Proposition 2.15 (Best-Realization Models)** [prop:best]. -/
theorem proposition_2_15 (hmax : ∀ w, w ≠ w₀ → v w < v w₀) (hb : ∀ w, b < v w)
    (I : ℕ → Set W) (g : Set W) :
    let M := intensional (best v b) I g
    M.DN ∧ M.NecImpGood ∧ (M.Distribution ∧ M.EvilClause) ∧
      (M.Condition1 ∧ M.Condition2 ∧ M.Condition3) ∧ M.LPP ∧
      (∀ S T : Set W, S ⊆ T → best v b S ≤ best v b T) ∧
      (∀ φ, (M ⊨ δ φ ↔ M.Sat (hat _ I g w₀) φ) ∧ (M ⊨ ε φ ↔ ¬ M.Sat (hat _ I g w₀) φ)) ∧
      ∀ S : Set W, best v b S ≠ best v b Sᶜ := by
  intro M
  have h := best_lt_iff hmax hb
  have hI : M.HasIdeal := intensional_hasIdeal h
  have hA := intensional_idealAt (I := I) (g := g) h
  refine ⟨hI.dn, hI.nig, ⟨hI.dist, hI.evilClause⟩, hI.conditions,
    intensional_lpp h fun S hS T => best_peak hmax hb hS T, fun S T hST => best_mono hb hST,
    fun φ => ⟨hA φ, ?_⟩, intensional_no_neutral h⟩
  rw [← hA φ]; exact hI.evil_iff_not_good

/-- Section 2.5: best-realization models in which `𝔤` is contingent are intended. -/
theorem best_intended (hmax : ∀ w, w ≠ w₀ → v w < v w₀) (hb : ∀ w, b < v w)
    (I : ℕ → Set W) {g : Set W} (h₁ : g.Nonempty) (h₂ : g ≠ Set.univ) :
    (intensional (best v b) I g).Intended :=
  intensional_intended (best_lt_iff hmax hb) (best_mono hb) h₁ h₂

/-- Section 2.2.1: put `A_w(φ) = v(w)` if `φ` holds at `w` and `A_w(φ) = ⊥_V` otherwise; then the
best-realization value is the supremum, here the maximum, of the values `A_w(φ)`. -/
theorem best_eq_sup_of_local (hb : ∀ w, b < v w) (S : Set W) :
    open Classical in IsGreatest (Set.range fun w => if w ∈ S then v w else b) (best v b S) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [best_empty]
    refine ⟨⟨Classical.arbitrary W, by simp⟩, ?_⟩
    rintro _ ⟨w, rfl⟩; simp
  · constructor
    · obtain ⟨w, hw, he⟩ := (best_isGreatest (v := v) (b := b) hS).1
      exact ⟨w, by simp only [ite_eq_left hw]; exact he⟩
    · rintro _ ⟨w, rfl⟩
      by_cases hw : w ∈ S
      · simp only [ite_eq_left hw]; exact le_best hw
      · simp only [ite_eq_right hw]
        obtain ⟨w', hw'⟩ := hS
        exact (hb w').le.trans (le_best hw')

/-! ### Revision (Proposition 2.16) -/

/-- **Proposition 2.16 (Revision)** [prop:revision].  The hypotheses `hr₁` and `hr₂` say that `r`
fixes every member of `S` and sends every other world to a member of `S` of greatest value. -/
theorem proposition_2_16 (hmax : ∀ w, w ≠ w₀ → v w < v w₀) (hb : ∀ w, b < v w)
    {S : Set W} (_hS : S.Nonempty) {r : W → W} (hr₁ : ∀ w ∈ S, r w = w)
    (hr₂ : ∀ w ∉ S, r w ∈ S ∧ ∀ u ∈ S, v u ≤ v (r w)) :
    best v b Sᶜ < best v b S ↔ ∀ w, v w ≤ v (r w) := by
  rw [best_lt_iff hmax hb]
  constructor
  · intro h₀ w
    by_cases hw : w ∈ S
    · rw [hr₁ w hw]
    · refine le_trans ?_ ((hr₂ w hw).2 w₀ h₀)
      by_cases he : w = w₀
      · rw [he]
      · exact (hmax w he).le
  · intro h
    by_contra h₀
    have hne : r w₀ ≠ w₀ := fun he => h₀ (he ▸ (hr₂ w₀ h₀).1)
    exact absurd (h w₀) (not_le.2 (hmax _ hne))

/-- Remark 2.17: with revision to a *closest* member of `S` the equivalence of Proposition 2.16
fails.  Let `S = {w*, w₁}` where `v(w₂) > v(w₁)` and `w₁` is the member of `S` closest to `w₂`. -/
theorem revision_to_closest_fails (hmax : ∀ w, w ≠ w₀ → v w < v w₀) (hb : ∀ w, b < v w)
    {w₁ w₂ : W} (hv : v w₁ < v w₂) {r : W → W} (hr : r w₂ = w₁) :
    best v b ({w₀, w₁} : Set W)ᶜ < best v b {w₀, w₁} ∧ ¬ ∀ w, v w ≤ v (r w) :=
  ⟨(best_lt_iff hmax hb _).2 (by simp), fun h => absurd (h w₂) (by rw [hr]; exact not_le.2 hv)⟩

/-- Section 3.4.1: in a best-realization model the value of a proposition that holds at some world is
both the least value among its necessary conditions and the greatest value among the worlds at which
it holds. -/
theorem best_min_and_max (hb : ∀ w, b < v w) (I : ℕ → Set W) (g : Set W) (φ : Fml)
    (hφ : (dens (best v b) I g φ).Nonempty) :
    let M := intensional (best v b) I g
    M.IsMin (M.conseq φ) (M.val φ) ∧ IsGreatest (v '' dens (best v b) I g φ) (M.val φ) :=
  ⟨Model.theorem_3_16 (intensional_mv (best_mono hb)) φ, best_isGreatest hφ⟩

end Intensional

end AL
