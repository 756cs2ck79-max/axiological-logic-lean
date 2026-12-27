import AxiologicalLogic.Incompleteness

/-!
# Ranges of valuations and value gaps (Sections 5.5.2 and 5.5.3)

Definition 5.11, Theorem 5.12, Proposition 5.13 and the claims of the text.  In these sections the
paper speaks about *propositions* and not about formulas, and several value assignments share the
propositions and the worlds.  So the notions of Section 2 are repeated here for a `Frame` and a value
assignment `A : F.Prp → V`, with quantifiers over all propositions, expressible or not.
-/

namespace AL

universe u v

namespace Frame

variable (F : Frame.{u}) {V : Type v} [LinearOrder V] (A : F.Prp → V)

/-- `q` *follows from* `p`: `q` belongs to every world to which `p` belongs (Section 5.5.2). -/
def Follows (p q : F.Prp) : Prop := ∀ w ∈ F.W, p ∈ w → q ∈ w

/-- `p` belongs to every world. -/
def Necessary (p : F.Prp) : Prop := ∀ w ∈ F.W, p ∈ w

/-- **Definition 5.11**, first part [def:necessitarian-goods]: `p` is *good on* `A`. -/
def GoodOn (p : F.Prp) : Prop := A (F.neg p) < A p

/-- `p` is evil on `A`. -/
def EvilOn (p : F.Prp) : Prop := A p < A (F.neg p)

/-- `p` is neutral on `A`. -/
def NeutralOn (p : F.Prp) : Prop := A p = A (F.neg p)

/-- (MV) for all propositions. -/
def PMV : Prop := ∀ p q, F.Follows p q → A p ≤ A q

/-- (DN) for all propositions. -/
def PDN : Prop := ∀ p, A (F.neg (F.neg p)) = A p

/-- Non-Degeneracy for propositions. -/
def PNonDegeneracy : Prop := ∃ p, A p ≠ A (F.neg p)

/-- Distribution for all propositions. -/
def PDistribution : Prop := ∀ p q, F.GoodOn A (F.or p q) ↔ F.GoodOn A p ∨ F.GoodOn A q

/-- Necessity Implies Goodness for all propositions. -/
def PNecImpGood : Prop := ∀ p, F.Necessary p → F.GoodOn A p

variable {F A} {p q : F.Prp}

theorem Follows.refl (p : F.Prp) : F.Follows p p := fun _ _ h => h

theorem Follows.trans {r : F.Prp} (h₁ : F.Follows p q) (h₂ : F.Follows q r) : F.Follows p r :=
  fun w hw h => h₂ w hw (h₁ w hw h)

theorem Follows.neg (h : F.Follows p q) : F.Follows (F.neg q) (F.neg p) := fun w hw hq => by
  rw [F.neg_mem w hw] at hq ⊢; exact fun hp => hq (h w hw hp)

theorem follows_neg_neg (p : F.Prp) :
    F.Follows p (F.neg (F.neg p)) ∧ F.Follows (F.neg (F.neg p)) p :=
  ⟨fun w hw h => by rw [F.neg_mem w hw, F.neg_mem w hw, not_not]; exact h,
    fun w hw h => by rwa [F.neg_mem w hw, F.neg_mem w hw, not_not] at h⟩

/-- Some proposition belongs to every world, for instance `or p (neg p)`. -/
theorem necessary_or_neg (p : F.Prp) : F.Necessary (F.or p (F.neg p)) := fun w hw => by
  rw [F.or_mem w hw, F.neg_mem w hw]; exact em _

theorem Necessary.follows (hq : F.Necessary q) (p : F.Prp) : F.Follows p q := fun w hw _ => hq w hw

/-- (MV) implies (DN), as in Theorem 2.8(3). -/
theorem PMV.dn (h : F.PMV A) : F.PDN A := fun p =>
  le_antisymm (h _ _ (follows_neg_neg p).2) (h _ _ (follows_neg_neg p).1)

/-- The step used in Theorem 5.12: by (MV), what follows from a good proposition is good. -/
theorem PMV.good_of_follows (h : F.PMV A) (hp : F.GoodOn A p) (hpq : F.Follows p q) : F.GoodOn A q :=
  calc A (F.neg q) ≤ A (F.neg p) := h _ _ hpq.neg
    _ < A p := hp
    _ ≤ A q := h _ _ hpq

theorem not_good_and_good_neg (h : F.PDN A) : ¬ (F.GoodOn A p ∧ F.GoodOn A (F.neg p)) := by
  rintro ⟨h₁, h₂⟩
  unfold GoodOn at h₂
  rw [h] at h₂
  exact lt_asymm h₁ h₂

/-- By (MV), two propositions that are good on `A` share a world. -/
theorem PMV.exists_common_world (h : F.PMV A) (hp : F.GoodOn A p) (hq : F.GoodOn A q) :
    ∃ w ∈ F.W, p ∈ w ∧ q ∈ w := by
  by_contra hne
  push Not at hne
  have hf : F.Follows p (F.neg q) := fun w hw hpw => (F.neg_mem w hw q).2 (hne w hw hpw)
  exact not_good_and_good_neg h.dn ⟨hq, h.good_of_follows hp hf⟩

theorem not_good_of_impossible (h : F.PMV A) (hp : ∀ w ∈ F.W, p ∉ w) : ¬ F.GoodOn A p := fun hg => by
  obtain ⟨w, hw, h₁, _⟩ := h.exists_common_world hg hg
  exact hp w hw h₁

end Frame

/-! ### Possible and necessitarian goods -/

section Range

variable {F : Frame.{u}} {V : Type v} [LinearOrder V] {J : Type*} (A : J → F.Prp → V)

/-- **Definition 5.11 (Possible and Necessitarian Goods)** [def:necessitarian-goods]: `p` is a
*possible good* of the range `(A i)`. -/
def PossibleGood (p : F.Prp) : Prop := ∃ i, F.GoodOn (A i) p

/-- **Definition 5.11 (Possible and Necessitarian Goods)** [def:necessitarian-goods]: `p` is a
*necessitarian good* of the range `(A i)`. -/
def NecessitarianGood (p : F.Prp) : Prop := ∀ i, F.GoodOn (A i) p

variable {A} {p : J → F.Prp} {q r : F.Prp}

/-- **Theorem 5.12(1) (Necessitarian Goods)** [thm:necessitarian-goods].  The members of
`⋂ pᵢ^⇒` are the `q` that follow from every `pᵢ`. -/
theorem theorem_5_12_1 (hA : ∀ i, F.PMV (A i)) (hp : ∀ i, F.GoodOn (A i) (p i))
    (hq : ∀ i, F.Follows (p i) q) : NecessitarianGood A q :=
  fun i => (hA i).good_of_follows (hp i) (hq i)

/-- **Theorem 5.12(2) (Necessitarian Goods)** [thm:necessitarian-goods]. -/
theorem theorem_5_12_2 (hA : ∀ i, F.PMV (A i)) (hp : ∀ i, F.GoodOn (A i) (p i))
    (h₁ : ∀ i, ∃! w, w ∈ F.W ∧ p i ∈ w) :
    NecessitarianGood A q ↔ ∀ i, F.Follows (p i) q := by
  refine ⟨fun hq i => ?_, theorem_5_12_1 hA hp⟩
  by_contra hn
  unfold Frame.Follows at hn
  push Not at hn
  obtain ⟨w, hw, hpw, hqw⟩ := hn
  -- `neg q` belongs to the one world to which `p i` belongs
  have hf : F.Follows (p i) (F.neg q) := fun w' hw' hpw' => by
    rw [(h₁ i).unique ⟨hw', hpw'⟩ ⟨hw, hpw⟩, F.neg_mem w hw]; exact hqw
  exact Frame.not_good_and_good_neg (hA i).dn ⟨hq i, (hA i).good_of_follows (hp i) hf⟩

/-- **Theorem 5.12(3) (Necessitarian Goods)** [thm:necessitarian-goods]. -/
theorem theorem_5_12_3 (hA : ∀ i, F.PMV (A i)) (hp : ∀ i, F.GoodOn (A i) (p i))
    (h₁ : ∀ i, ∃! w, w ∈ F.W ∧ p i ∈ w) (h₂ : ∀ w ∈ F.W, ∃ i, p i ∈ w) :
    (NecessitarianGood A q ↔ F.Necessary q) ∧ (PossibleGood A q ↔ ∃ w ∈ F.W, q ∈ w) := by
  constructor
  · rw [theorem_5_12_2 hA hp h₁]
    refine ⟨fun h w hw => ?_, fun h i => h.follows _⟩
    obtain ⟨i, hi⟩ := h₂ w hw
    exact h i w hw hi
  · constructor
    · rintro ⟨i, hi⟩
      by_contra hne
      push Not at hne
      exact Frame.not_good_of_impossible (hA i) hne hi
    · rintro ⟨w, hw, hq⟩
      obtain ⟨i, hi⟩ := h₂ w hw
      refine ⟨i, (hA i).good_of_follows (hp i) fun w' hw' hpw' => ?_⟩
      rwa [(h₁ i).unique ⟨hw', hpw'⟩ ⟨hw, hi⟩]

/-! #### The text after Theorem 5.12 -/

/-- `q` follows from a proposition and from its negation iff `q` is necessary. -/
theorem follows_from_both_iff (p q : F.Prp) :
    F.Follows p q ∧ F.Follows (F.neg p) q ↔ F.Necessary q := by
  refine ⟨fun ⟨h₁, h₂⟩ w hw => ?_, fun h => ⟨h.follows _, h.follows _⟩⟩
  by_cases hp : p ∈ w
  · exact h₁ w hw hp
  · exact h₂ w hw ((F.neg_mem w hw p).2 hp)

/-- "The necessary propositions […] belong to the intersection whatever the range is", so they are
necessitarian goods if every valuation of the range makes something good. -/
theorem necessary_necessitarianGood (hA : ∀ i, F.PMV (A i)) (hp : ∀ i, F.GoodOn (A i) (p i))
    (hq : F.Necessary q) : NecessitarianGood A q := theorem_5_12_1 hA hp fun _ => hq.follows _

/-- "If we used all possible goods at once, only the necessary propositions would remain."  The
hypothesis that something is a possible good is implicit in the text; without it every proposition
would remain, since nothing would have to be followed from. -/
theorem all_possible_goods (hA : ∀ i, F.PMV (A i)) (hsome : ∃ p, PossibleGood A p) :
    (∀ p, PossibleGood A p → F.Follows p q) ↔ F.Necessary q := by
  refine ⟨fun h => ?_, fun h p _ => h.follows p⟩
  obtain ⟨p, i, hi⟩ := hsome
  have hn := Frame.necessary_or_neg p
  have : PossibleGood A (F.or p (F.neg p)) := ⟨i, (hA i).good_of_follows hi (hn.follows p)⟩
  exact fun w hw => h _ this w hw (hn w hw)

/-- "If the range has one member, all goods of that valuation are necessitarian goods."  Part (1) then
says that every necessary proposition is good if anything is. -/
theorem one_member_range [Unique J] (hA : F.PMV (A default)) :
    (∀ p, NecessitarianGood A p ↔ F.GoodOn (A default) p) ∧
      ((∃ p, F.GoodOn (A default) p) → F.PNecImpGood (A default)) := by
  refine ⟨fun p => ⟨fun h => h default, fun h i => by rw [Unique.eq_default i]; exact h⟩, ?_⟩
  rintro ⟨p, hp⟩ q hq
  exact hA.good_of_follows hp (hq.follows p)

/-- "If the ideal of each valuation is realized at a world, the necessitarian goods are the propositions
that belong to all of these worlds." -/
theorem necessitarian_of_ideals {w : J → Set F.Prp} (hw : ∀ i q, F.GoodOn (A i) q ↔ q ∈ w i) :
    NecessitarianGood A q ↔ ∀ i, q ∈ w i := forall_congr' fun i => hw i q

/-- "What is given up is Distribution": if `q` is good on one valuation of the range and `neg q` on
another, neither is a necessitarian good, but their disjunction is one, provided that every valuation
of the range makes something good. -/
theorem distribution_given_up (hA : ∀ i, F.PMV (A i)) (hp : ∀ i, F.GoodOn (A i) (p i)) {i j : J}
    (hi : F.GoodOn (A i) q) (hj : F.GoodOn (A j) (F.neg q)) :
    ¬ NecessitarianGood A q ∧ ¬ NecessitarianGood A (F.neg q) ∧
      NecessitarianGood A (F.or q (F.neg q)) :=
  ⟨fun h => Frame.not_good_and_good_neg (hA j).dn ⟨h j, hj⟩,
    fun h => Frame.not_good_and_good_neg (hA i).dn ⟨hi, h i⟩,
    necessary_necessitarianGood hA hp (Frame.necessary_or_neg q)⟩

/-! #### The valuation `B` of the necessitarian goods -/

open Classical in
variable (A) in
/-- The valuation `B` of Section 5.5.2: `hi` for the necessitarian goods, `lo` for the propositions
whose negation is one, `mid` otherwise. -/
noncomputable def rangeValue (lo mid hi : V) (q : F.Prp) : V :=
  if NecessitarianGood A q then hi else if NecessitarianGood A (F.neg q) then lo else mid

variable {lo mid hi : V}

theorem necessitarian_neg_neg (hA : ∀ i, F.PMV (A i)) :
    NecessitarianGood A (F.neg (F.neg q)) ↔ NecessitarianGood A q :=
  forall_congr' fun i => ⟨fun h => (hA i).good_of_follows h (Frame.follows_neg_neg q).2,
    fun h => (hA i).good_of_follows h (Frame.follows_neg_neg q).1⟩

theorem not_necessitarian_both [Nonempty J] (hA : ∀ i, F.PMV (A i)) :
    ¬ (NecessitarianGood A q ∧ NecessitarianGood A (F.neg q)) := fun h =>
  Frame.not_good_and_good_neg (hA (Classical.arbitrary J)).dn ⟨h.1 _, h.2 _⟩

/-- "Then `B` satisfies (MV)." -/
theorem rangeValue_mv [Nonempty J] (hA : ∀ i, F.PMV (A i)) (h₁ : lo < mid) (h₂ : mid < hi) :
    F.PMV (rangeValue A lo mid hi) := by
  intro q r hf
  have up : NecessitarianGood A q → NecessitarianGood A r := fun h i =>
    (hA i).good_of_follows (h i) hf
  have down : NecessitarianGood A (F.neg r) → NecessitarianGood A (F.neg q) := fun h i =>
    (hA i).good_of_follows (h i) hf.neg
  have hq := not_necessitarian_both (q := q) hA
  unfold rangeValue
  by_cases k₁ : NecessitarianGood A q
  · simp [k₁, up k₁]
  · by_cases k₂ : NecessitarianGood A r
    · rw [ite_eq_right k₁, ite_eq_left k₂]
      split_ifs
      · exact (h₁.trans h₂).le
      · exact h₂.le
    · by_cases k₃ : NecessitarianGood A (F.neg r)
      · simp [k₁, k₂, k₃, down k₃]
      · rw [ite_eq_right k₁, ite_eq_right k₂, ite_eq_right k₃]
        split_ifs
        · exact h₁.le
        · exact le_rfl

/-- "… and the propositions that are good on `B` are exactly the necessitarian goods"; the evil ones
are those whose negation is a necessitarian good, and all others are neutral on `B`. -/
theorem rangeValue_status [Nonempty J] (hA : ∀ i, F.PMV (A i)) (h₁ : lo < mid) (h₂ : mid < hi)
    (q : F.Prp) :
    (F.GoodOn (rangeValue A lo mid hi) q ↔ NecessitarianGood A q) ∧
      (F.EvilOn (rangeValue A lo mid hi) q ↔ NecessitarianGood A (F.neg q)) ∧
      (F.NeutralOn (rangeValue A lo mid hi) q ↔
        ¬ NecessitarianGood A q ∧ ¬ NecessitarianGood A (F.neg q)) := by
  have hq := not_necessitarian_both (q := q) hA
  have h₃ := h₁.trans h₂
  unfold Frame.GoodOn Frame.EvilOn Frame.NeutralOn rangeValue
  rw [necessitarian_neg_neg hA]
  by_cases k₁ : NecessitarianGood A q
  · have k₂ : ¬ NecessitarianGood A (F.neg q) := fun h => hq ⟨k₁, h⟩
    simp [k₁, k₂, h₃, h₃.le, h₃.ne']
  · by_cases k₂ : NecessitarianGood A (F.neg q) <;> simp [k₁, k₂, h₃, h₃.le, h₃.ne]

/-- "A proposition that is good on some valuations of the range and not on others is neutral on
`B`." -/
theorem rangeValue_neutral [Nonempty J] (hA : ∀ i, F.PMV (A i)) (h₁ : lo < mid) (h₂ : mid < hi)
    {i j : J} (hi' : F.GoodOn (A i) q) (hj : ¬ F.GoodOn (A j) q) :
    F.NeutralOn (rangeValue A lo mid hi) q :=
  (rangeValue_status hA h₁ h₂ q).2.2.2
    ⟨fun h => hj (h j), fun h => Frame.not_good_and_good_neg (hA i).dn ⟨hi', h i⟩⟩

end Range

/-- For the intensional frame, (MV) for all propositions is monotonicity of `a`. -/
theorem intensional_pmv {V : Type v} [LinearOrder V] {W : Type u} [Nonempty W] {a : Set W → V}
    (h : Monotone a) (I : ℕ → Set W) (g : Set W) : (intensional a I g).toFrame.PMV a :=
  fun _ _ hf => h fun w hw => hf _ ⟨w, rfl⟩ hw

/-- "From the valuations of `M₁` and `M₂` we obtain in this way the valuation of `M₃` in the gap with
neutrality": the range consists of the two best-realization valuations of Lemma 2.2, with the numerals
of the paper. -/
theorem rangeValue_gap_models (I : ℕ → Set (Fin 2)) (g : Set (Fin 2)) (lo mid hi : ℕ) :
    let F := (intensional (threeValues lo mid hi) I g).toFrame
    let A : Bool → F.Prp → ℕ := fun b => cond b (best (![10, 3] : Fin 2 → ℕ) 0) (best ![5, 10] 0)
    rangeValue (F := F) A lo mid hi = threeValues lo mid hi := by
  intro F A
  have h₁ : ∀ S : Set (Fin 2), F.GoodOn (A true) S ↔ 0 ∈ S := modelOne_good
  have h₂ : ∀ S : Set (Fin 2), F.GoodOn (A false) S ↔ 1 ∈ S := fun S =>
    best_lt_iff (w₀ := (1 : Fin 2)) (by decide) (by decide) S
  have key : ∀ S : Set (Fin 2), NecessitarianGood A S ↔ S = Set.univ := fun S => by
    rw [Set.eq_univ_iff_forall, Fin.forall_fin_two, ← h₁, ← h₂]
    exact ⟨fun h => ⟨h true, h false⟩, fun h b => by cases b; exacts [h.2, h.1]⟩
  refine funext fun (S : Set (Fin 2)) => ?_
  have hneg : NecessitarianGood A (F.neg S) ↔ S = ∅ := by
    rw [key (F.neg S)]; exact Set.compl_univ_iff
  unfold rangeValue threeValues
  by_cases hS : S = ∅
  · have hu : ¬ S = Set.univ := fun h => Set.empty_ne_univ (hS.symm.trans h)
    rw [ite_eq_right (mt (key S).1 hu), ite_eq_left (hneg.2 hS), ite_eq_left hS]
  · by_cases hu : S = Set.univ
    · rw [ite_eq_left ((key S).2 hu), ite_eq_right hS, ite_eq_left hu]
    · rw [ite_eq_right (mt (key S).1 hu), ite_eq_right (mt hneg.1 hS), ite_eq_right hS, ite_eq_right hu]

/-! ### The object language -/

section ObjectLanguage

variable {Ax : Set Fml}

/-- Closure under tautological consequence of a finite list of theorems. -/
theorem Prov.tcList {φ : Fml} (l : List Fml) (hl : ∀ χ ∈ l, Prov Ax χ)
    (h : ∀ v, BoolVal v → (∀ χ ∈ l, v χ) → v φ) : Prov Ax φ := by
  induction l generalizing φ with
  | nil => exact .taut fun v hv => h v hv (by simp)
  | cons χ l ih =>
    refine .mp (φ := χ) (ih (fun θ hθ => hl θ (by simp [hθ])) fun v hv hv' => ?_) (hl χ (by simp))
    rw [hv.imp]
    exact fun hχ => h v hv (by simpa [hχ] using hv')

/-- The object-language form of Theorem 5.12(1), for `n` formulas `φ₁, …, φₙ`; it uses only
MONO. -/
theorem theorem_5_12_1_object (h : axioms {.MONO} ⊆ Ax) (l : List Fml) (ψ : Fml) :
    Prov Ax (Fml.conj (l.map fun φ => □(φ ➝ ψ)) ➝ Fml.disj (l.map fun φ => δ φ) ➝ δ ψ) := by
  refine .tcList (l.map fun φ => □(φ ➝ ψ) ⋏ δ φ ➝ δ ψ) ?_ fun v hv hl => ?_
  · intro χ hχ
    obtain ⟨φ, _, rfl⟩ := List.mem_map.1 hχ
    exact .monoAx h φ ψ
  · rw [hv.imp, hv.imp, hv.conj, hv.disj]
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hl ⊢
    rintro h₁ φ hφ hφ'
    exact (hv.imp _ _).1 (hl φ hφ) ((hv.and _ _).2 ⟨h₁ φ hφ, hφ'⟩)

/-- The example of the text: someone knows something, someone enjoys something, some people are friends;
each of these implies that someone exists.  This is the case of three formulas. -/
theorem three_possible_goods (φ₁ φ₂ φ₃ ψ : Fml) :
    ⊢ (□(φ₁ ➝ ψ) ⋏ □(φ₂ ➝ ψ) ⋏ □(φ₃ ➝ ψ) ➝ δ φ₁ ⋎ δ φ₂ ⋎ δ φ₃ ➝ δ ψ) :=
  theorem_5_12_1_object (axioms_subset _) [φ₁, φ₂, φ₃] ψ

/-- "`◇δ(φ)`, `δ(φ)` and `□δ(φ)` are equivalent in `AL`, by IP and S5." -/
theorem good_rigid (h : axioms {.IP} ⊆ Ax) (φ : Fml) :
    Prov Ax (◇(δ φ) ⭤ δ φ) ∧ Prov Ax (δ φ ⭤ □(δ φ)) := by
  have s₁ : Prov Ax (δ φ ➝ □(δ φ)) := .ip h φ
  -- `¬□δφ` implies `□¬□δφ`, hence `□¬δφ`
  have s₂ : Prov Ax (□(∼□(δ φ)) ➝ □(∼(δ φ))) := .box_mono (s₁.tc1 (by bool_taut))
  have s₃ := Prov.not_box_imp_box_not_box (Ax := Ax) (δ φ)
  have s₄ : Prov Ax (□(∼(δ φ)) ➝ ∼(δ φ)) := .T _
  have s₅ : Prov Ax (□(δ φ) ➝ δ φ) := .T _
  exact ⟨.tc4 s₂ s₃ s₄ s₅ (by unfold Fml.dia; bool_taut), .tc2 s₁ s₅ (by bool_taut)⟩

end ObjectLanguage

/-! ### Section 5.5.3: value gaps -/

section ValueGaps

variable {F : Frame.{u}} {V : Type v} [LinearOrder V]

/-- A comparison of values holds only if both values exist (Section 5.5.3). -/
def ValLT (a b : Option V) : Prop := ∃ x y, a = some x ∧ b = some y ∧ x < y

/-- "At most", for values that both exist. -/
def ValLE (a b : Option V) : Prop := ∃ x y, a = some x ∧ b = some y ∧ x ≤ y

/-- Sameness of value, for values that both exist. -/
def ValEQ (a b : Option V) : Prop := ∃ x, a = some x ∧ b = some x

variable (A : F.Prp → Option V)

/-- `p` has a *value gap*. -/
def Gap (p : F.Prp) : Prop := A p = none

/-- (DN) for a partial value assignment: `neg (neg p)` has a value iff `p` has one, and then the two
values are the same. -/
def PartialDN : Prop := ∀ p, A (F.neg (F.neg p)) = A p

/-- `p` is good, evil, neutral on a partial value assignment. -/
def PGood (p : F.Prp) : Prop := ValLT (A (F.neg p)) (A p)
@[inherit_doc PGood] def PEvil (p : F.Prp) : Prop := ValLT (A p) (A (F.neg p))
@[inherit_doc PGood] def PNeutral (p : F.Prp) : Prop := ValEQ (A p) (A (F.neg p))

variable {A} {p : F.Prp}

/-- `PartialDN` says what the text says in words. -/
theorem partialDN_iff : PartialDN A ↔ ∀ p, (Gap A (F.neg (F.neg p)) ↔ Gap A p) ∧
    ∀ x y, A (F.neg (F.neg p)) = some x → A p = some y → x = y := by
  refine ⟨fun h p => ⟨by unfold Gap; rw [h p], fun x y hx hy => ?_⟩, fun h p => ?_⟩
  · rw [h p, hy] at hx; exact (Option.some.inj hx).symm
  · obtain ⟨h₁, h₂⟩ := h p
    cases hx : A (F.neg (F.neg p)) with
    | none => exact (h₁.1 hx).symm
    | some x =>
      cases hy : A p with
      | none => exact absurd (h₁.2 hy) (by unfold Gap; rw [hx]; simp)
      | some y => rw [h₂ x y hx hy]

/-- **Proposition 5.13(1) (Value Gaps)** [prop:value-gaps]. -/
theorem proposition_5_13_1 (hDN : PartialDN A) (hp : Gap A p) :
    (¬ PGood A p ∧ ¬ PEvil A p ∧ ¬ PNeutral A p) ∧
      (¬ PGood A (F.neg p) ∧ ¬ PEvil A (F.neg p) ∧ ¬ PNeutral A (F.neg p)) := by
  have h₂ : A (F.neg (F.neg p)) = none := (hDN p).trans hp
  unfold Gap at hp
  simp [PGood, PEvil, PNeutral, ValLT, ValEQ, hp, h₂]

/-- **Proposition 5.13(2) (Value Gaps)** [prop:value-gaps]: no good proposition is more valuable
than `p`. -/
theorem proposition_5_13_2 (hp : Gap A p) (q : F.Prp) (_ : PGood A q) : ¬ ValLT (A p) (A q) := by
  unfold Gap at hp; simp [ValLT, hp]

/-- **Proposition 5.13(3) (Value Gaps)** [prop:value-gaps]: (MV) fails for propositions. -/
theorem proposition_5_13_3 (hp : Gap A p) : ∃ q, F.Follows q p ∧ ¬ ValLE (A q) (A p) := by
  refine ⟨F.neg (F.or p (F.neg p)), fun w hw h => ?_, ?_⟩
  · exact absurd (Frame.necessary_or_neg p w hw) ((F.neg_mem w hw _).1 h)
  · unfold Gap at hp; simp [ValLE, hp]

/-- After Proposition 5.13: if some proposition is good, good dominance fails at a value gap. -/
theorem dominance_fails_at_gap (hp : Gap A p) (hq : ∃ q, PGood A q) :
    ¬ ∀ q r, PGood A q → ¬ PGood A r → ValLT (A r) (A q) := fun h => by
  obtain ⟨q, hq⟩ := hq
  have hp' : ¬ PGood A p := by unfold Gap at hp; simp [PGood, ValLT, hp]
  exact proposition_5_13_2 hp q hq (h q p hq hp')

/-- After Proposition 5.13, first way to admit gaps: if comparisons hold vacuously where a value is
missing, a proposition with a gap is good, evil and neutral at once. -/
theorem vacuous_comparisons (hp : Gap A p) :
    (∀ x y, A (F.neg p) = some x → A p = some y → x < y) ∧
      (∀ x y, A p = some x → A (F.neg p) = some y → x < y) ∧
      ∀ x y, A p = some x → A (F.neg p) = some y → x = y := by
  unfold Gap at hp; simp [hp]

/-- After Proposition 5.13, second way: Trichotomy, good dominance and (MV) restricted to propositions
that have values.  "This is consistent": on two worlds let only the empty set and the set of both
worlds have values. -/
theorem restricted_principles_consistent {lo hi : V} (h : lo < hi) (I : ℕ → Set (Fin 2))
    (g : Set (Fin 2)) : ∃ (F : Frame.{0}) (A : F.Prp → Option V),
      PartialDN A ∧ (∃ p, Gap A p) ∧ (∃ p, PGood A p) ∧
      (∀ p, ¬ Gap A p → ¬ Gap A (F.neg p) →
        (PGood A p ∧ ¬ PEvil A p ∧ ¬ PNeutral A p) ∨ (¬ PGood A p ∧ PEvil A p ∧ ¬ PNeutral A p) ∨
          (¬ PGood A p ∧ ¬ PEvil A p ∧ PNeutral A p)) ∧
      (∀ p q, ¬ Gap A p → ¬ Gap A q → PGood A q → ¬ PGood A p → ValLT (A p) (A q)) ∧
      ∀ p q, ¬ Gap A p → ¬ Gap A q → F.Follows p q → ValLE (A p) (A q) := by
  classical
  let A : Set (Fin 2) → Option V := fun S =>
    if S = ∅ then some lo else if S = Set.univ then some hi else none
  have he : A ∅ = some lo := by simp [A]
  have hu : A Set.univ = some hi := by simp [A, Set.univ_nonempty.ne_empty]
  have hgap : ∀ S, ¬ A S = none → S = ∅ ∨ S = Set.univ := fun S hS => by
    by_contra hne; push Not at hne; exact hS (by simp [A, hne.1, hne.2])
  have hgood : ValLT (A (Set.univ)ᶜ) (A Set.univ) := by
    rw [Set.compl_univ, he, hu]; exact ⟨lo, hi, rfl, rfl, h⟩
  refine ⟨(intensional (threeValues 0 1 2) I g).toFrame, A,
    fun (S : Set (Fin 2)) => congrArg A (compl_compl S),
    ⟨({0} : Set (Fin 2)), ?_⟩, ⟨(Set.univ : Set (Fin 2)), hgood⟩, ?_, ?_, ?_⟩
  · have : ({0} : Set (Fin 2)) ≠ ∅ := (Set.singleton_nonempty _).ne_empty
    change (if _ then _ else if _ then _ else _) = none
    rw [ite_eq_right this, ite_eq_right singleton_zero_ne_univ]
  · intro S hS _
    rcases hgap S hS with rfl | rfl
    · refine Or.inr (Or.inl ?_)
      change ¬ ValLT (A ∅ᶜ) (A ∅) ∧ ValLT (A ∅) (A ∅ᶜ) ∧ ¬ ValEQ (A ∅) (A ∅ᶜ)
      rw [Set.compl_empty, he, hu]
      simp [ValLT, ValEQ, h, h.le, h.ne']
    · refine Or.inl ?_
      change ValLT (A (Set.univ)ᶜ) (A Set.univ) ∧ ¬ ValLT (A Set.univ) (A (Set.univ)ᶜ) ∧
        ¬ ValEQ (A Set.univ) (A (Set.univ)ᶜ)
      rw [Set.compl_univ, he, hu]
      simp [ValLT, ValEQ, h, h.le, h.ne]
  · intro S T hS hT hg hng
    rcases hgap S hS with rfl | rfl
    · rcases hgap T hT with rfl | rfl
      · exact absurd hg hng
      · rw [he, hu]; exact ⟨lo, hi, rfl, rfl, h⟩
    · exact absurd hgood hng
  · intro S T hS hT hf
    rcases hgap S hS with rfl | rfl
    · rcases hgap T hT with rfl | rfl
      · rw [he]; exact ⟨lo, lo, rfl, rfl, le_rfl⟩
      · rw [he, hu]; exact ⟨lo, hi, rfl, rfl, h.le⟩
    · rcases hgap T hT with rfl | rfl
      · exact absurd (hf _ ⟨(0 : Fin 2), rfl⟩ (Set.mem_univ (0 : Fin 2))) (Set.notMem_empty (0 : Fin 2))
      · rw [hu]; exact ⟨hi, hi, rfl, rfl, le_rfl⟩

end ValueGaps

/-- After Proposition 5.13, the weaker principle: in an intended model, if `φ` and `ψ` are good and `χ`
is not, then `φ ∧ ψ` is more valuable than `φ ∧ χ`. -/
theorem shared_good_part {V : Type v} [LinearOrder V] {M : Model.{u} V} (hM : M.Intended)
    {φ ψ χ : Fml} (hφ : M.Good φ) (hψ : M.Good ψ) (hχ : ¬ M.Good χ) :
    M.val (φ ⋏ χ) < M.val (φ ⋏ ψ) :=
  Model.proposition_3_13_1 hM (hM.hasIdeal.good_and.2 ⟨hφ, hψ⟩)
    fun h => hχ (hM.hasIdeal.good_and.1 h).2

/-- "It excludes a value gap of `χ` only on the further assumption that `φ ∧ χ` then has a value gap as
well": with this assumption the principle excludes gaps. -/
theorem shared_good_part_excludes_gaps {F : Frame.{u}} {V : Type v} [LinearOrder V]
    {A : F.Prp → Option V} {conj : F.Prp → F.Prp → F.Prp}
    (hprinc : ∀ p q r, PGood A p → PGood A q → ¬ PGood A r → ValLT (A (conj p r)) (A (conj p q)))
    (hgap : ∀ p r, PGood A p → Gap A r → Gap A (conj p r)) (hsome : ∃ p, PGood A p) (r : F.Prp) :
    ¬ Gap A r := fun hr => by
  obtain ⟨p, hp⟩ := hsome
  have hr' : ¬ PGood A r := by
    have := hr; unfold Gap at this; simp [PGood, ValLT, this]
  obtain ⟨x, _, hx, -⟩ := hprinc p p r hp hp hr'
  rw [show A (conj p r) = none from hgap p r hp hr] at hx
  simp at hx

end AL
