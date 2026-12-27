# Coverage of *Axiological Logic* in Lean 4

This file says for every numbered item of the paper, and for the mathematical claims in its running text, what Lean has verified, under which name, and where the Lean statement and the text differ. The paper is [`Axiological-Logic.pdf`](Axiological-Logic.pdf), version of 27 December 2026.

## Result in brief

All 51 theorems, lemmas, propositions and corollaries of the paper have a complete Lean proof, and none of the Lean statements assumes more than the text says. Of the 17 definitions 16 are formalized; Definition 5.9 (NV) is a philosophical conjecture. The one example and the ten remarks are covered as far as they make formal claims. No proof has a gap (`sorry`), and the code declares no axioms: every theorem depends at most on the three standard axioms of Lean, `propext`, `Classical.choice` and `Quot.sound`.

For the running text the table has 113 groups of claims. 106 are proved as they stand, 1 is covered in part, and 6 are definitions.

## Status words

| Status | Meaning |
|---|---|
| definition | The notion is defined in Lean. Whether the definition captures the notion of the paper is a matter of reading, not of proof. |
| proved | Lean proves the statement. The hypotheses are those of the text, including the conditions that it places on all models, such as (DN). |
| proved in part | The formal part is proved; the remark says what is left out. |
| consequence | The item only draws together results that are proved; it has no Lean theorem of its own. |
| not formalized | No Lean counterpart; the remark gives the reason. |

The column “Proof” compares the Lean proof with the proof in the paper. “Shorter” means that Lean proves the same statement with fewer steps or fewer assumptions. A name such as `Model.theorem_2_8_1` stands for `AL.Model.theorem_2_8_1`; its hypotheses `M.DN`, `M.MV` and so on are explained in [`README.md`](README.md).

## Table 1. Numbered items

### Chapter 2. Language and semantics

| Item | Lean | Status | Proof | Remark |
|---|---|---|---|---|
| **Definition 2.1** (Model) | [`Frame`](AxiologicalLogic/Model.lean#L22), [`Model`](AxiologicalLogic/Model.lean#L39), [`Model.den`](AxiologicalLogic/Model.lean#L61), [`Model.Sat`](AxiologicalLogic/Model.lean#L75), [`Model.VI`](AxiologicalLogic/Model.lean#L220) | definition | – | The propositions of a model form a type, so they are a set in the sense of the text; a world is a set of propositions. [`Frame`](AxiologicalLogic/Model.lean#L22) is the part of the definition that does not mention values; Section 5.5 uses it. |
| **Lemma 2.2** (Underdetermination) | [`lemma_2_2`](AxiologicalLogic/Countermodels.lean#L79), [`lemma_2_2_general`](AxiologicalLogic/Countermodels.lean#L100), [`no_intended_model_of_subsingleton`](AxiologicalLogic/Countermodels.lean#L116) | proved | as in the text | [`lemma_2_2`](AxiologicalLogic/Countermodels.lean#L79) has the numbers of the text, [`lemma_2_2_general`](AxiologicalLogic/Countermodels.lean#L100) holds for every scale with two values. Two values are necessary: [`no_intended_model_of_subsingleton`](AxiologicalLogic/Countermodels.lean#L116). |
| **Definition 2.3** (Valuational Independence (VI)) | [`Model.VI`](AxiologicalLogic/Model.lean#L220), [`Model.vi_of_model`](AxiologicalLogic/Model.lean#L224) | definition | – | VI is a condition on families of value assignments indexed by the worlds. That every model satisfies it (text after the definition) is [`Model.vi_of_model`](AxiologicalLogic/Model.lean#L224). |
| **Proposition 2.4** (Semantic Independence) | [`Model.proposition_2_4`](AxiologicalLogic/Model.lean#L227), [`Model.proposition_2_4_box`](AxiologicalLogic/Model.lean#L230) | proved | as in the text | Holds in every model. |
| **Definition 2.5** (Non-Degeneracy) | [`Model.NonDegeneracy`](AxiologicalLogic/Principles.lean#L32) | definition | – |  |
| **Definition 2.6** (Common Conditions) | [`Model.CommonConditions`](AxiologicalLogic/Principles.lean#L35) | definition | – |  |
| **Definition 2.7** (No Necessary Evil) | [`Model.NoNecessaryEvil`](AxiologicalLogic/Principles.lean#L40) | definition | – |  |
| **Theorem 2.8** (Necessity Implies Goodness) | [`Model.theorem_2_8_1`](AxiologicalLogic/Principles.lean#L127), [`Model.theorem_2_8_2`](AxiologicalLogic/Principles.lean#L141), [`Model.theorem_2_8_3`](AxiologicalLogic/Principles.lean#L159), [`Model.necImpGood_iff`](AxiologicalLogic/Principles.lean#L182) | proved | as in the text | Parts (1) and (2) do not use (DN). [`Model.necImpGood_iff`](AxiologicalLogic/Principles.lean#L182) joins them to one equivalence. |
| **Definition 2.9** (Disjunction Semantics) | [`Model.Distribution`](AxiologicalLogic/Disjunction.lean#L25), [`Model.EvilClause`](AxiologicalLogic/Disjunction.lean#L30) | definition | – |  |
| **Definition 2.10** (Intensional Models) | [`intensional`](AxiologicalLogic/Intensional.lean#L25), [`intensional_dn`](AxiologicalLogic/Intensional.lean#L114), [`sat_hat`](AxiologicalLogic/Intensional.lean#L89) | definition | – | *W* need not be finite. That *M*(*W*, *a*) is a model is checked in the definition; (DN) and “*M*, *w* ⊨ φ iff *w* ∈ ⟦φ⟧” are the two theorems named here. |
| **Example 2.11** (Majority Model) | [`example_2_11`](AxiologicalLogic/Countermodels.lean#L243), [`example_2_11_clauses_fail`](AxiologicalLogic/Countermodels.lean#L266), [`majority_trivial_interpretation`](AxiologicalLogic/Countermodels.lean#L290) | proved | the text gives none | The conclusion “so both disjunction clauses fail” needs that {*w*₁} and {*w*₂} are expressible. The text assumes this for its examples (Section 2.2). Under the interpretation on which every variable and 𝔤 express *W* both clauses hold ([`majority_trivial_interpretation`](AxiologicalLogic/Countermodels.lean#L290)). |
| **Theorem 2.12** (Ideal World) | [`Model.theorem_2_12_1`](AxiologicalLogic/Disjunction.lean#L153), [`Model.theorem_2_12_2`](AxiologicalLogic/Disjunction.lean#L167), [`Model.theorem_2_12_3`](AxiologicalLogic/Disjunction.lean#L175), [`Model.theorem_2_12_3'`](AxiologicalLogic/Disjunction.lean#L187), [`Model.theorem_2_12_4`](AxiologicalLogic/Disjunction.lean#L207), [`Model.theorem_2_12_5`](AxiologicalLogic/Disjunction.lean#L216), [`Model.theorem_2_12_6`](AxiologicalLogic/Disjunction.lean#L239) | proved | as in the text |  |
| **Remark 2.13** (The Ideal) | [`remark_2_13_twoValued`](AxiologicalLogic/Countermodels.lean#L51), [`remark_2_13_infinite`](AxiologicalLogic/Extension.lean#L548), [`remark_2_13_infinite_formulas`](AxiologicalLogic/Extension.lean#L584), [`Model.HasIdeal.evilClause`](AxiologicalLogic/Disjunction.lean#L244) | proved | the text gives none | The converse holds for infinite *W*, too. In the infinite example no world realizes the ideal, not even for formulas, if the variables express suitable sets. |
| **Theorem 2.14** (Ideal-World Extension) | [`Model.extend`](AxiologicalLogic/Extension.lean#L77), [`Model.theorem_2_14_1`](AxiologicalLogic/Extension.lean#L164), [`Model.theorem_2_14_2`](AxiologicalLogic/Extension.lean#L149), [`Model.theorem_2_14_2'`](AxiologicalLogic/Extension.lean#L154), [`Model.theorem_2_14_3`](AxiologicalLogic/Extension.lean#L143) | proved | as in the text | That *M*\* is a model is checked in the definition [`Model.extend`](AxiologicalLogic/Extension.lean#L77). |
| **Proposition 2.15** (Best-Realization Models) | [`proposition_2_15`](AxiologicalLogic/Intensional.lean#L269), [`best`](AxiologicalLogic/Intensional.lean#L211), [`best_isGreatest`](AxiologicalLogic/Intensional.lean#L219), [`best_mono`](AxiologicalLogic/Intensional.lean#L231) | proved | as in the text |  |
| **Proposition 2.16** (Revision) | [`proposition_2_16`](AxiologicalLogic/Intensional.lean#L315) | proved | as in the text | That *W*₁ is not empty follows from the conditions on *r*. |
| **Remark 2.17** (The Scope of Best Realization) | [`remark_2_17_tie`](AxiologicalLogic/Countermodels.lean#L485), [`remark_2_17_third_world`](AxiologicalLogic/Countermodels.lean#L511), [`remark_2_17_tie_fails`](AxiologicalLogic/Countermodels.lean#L519), [`remark_2_17_infinite`](AxiologicalLogic/Countermodels.lean#L568), [`sup_realization`](AxiologicalLogic/Countermodels.lean#L539), [`revision_to_closest_fails`](AxiologicalLogic/Intensional.lean#L335) | proved | the text gives none | *Exactly* two worlds must share the greatest value: with a third one {*w*₁, *w*₂} would be neutral ([`remark_2_17_third_world`](AxiologicalLogic/Countermodels.lean#L511)). “So Distribution fails” needs that {*w*₁} and {*w*₂} are expressible, which the text assumes for its examples. (CO) fails there as well. |
| **Definition 2.18** (Intended Model) | [`Model.Intended`](AxiologicalLogic/Disjunction.lean#L279), [`Model.WitContingent`](AxiologicalLogic/Disjunction.lean#L275) | definition | – | The conditions are stated for formulas, so they concern only the expressible propositions ([`Model.intended_iff_expressible`](AxiologicalLogic/Expressible.lean#L81)). The variant with conditions on all propositions is [`Model.PIntended`](AxiologicalLogic/Choice.lean#L672); see Proposition 3.1. |
| **Remark 2.19** (What Monotonicity Adds) | [`remark_2_19_first`](AxiologicalLogic/Countermodels.lean#L390), [`Model.remark_2_19_revaluation`](AxiologicalLogic/Extension.lean#L329), [`Model.some_necessary_truth_good`](AxiologicalLogic/Extension.lean#L367), [`remark_2_19_pairModel`](AxiologicalLogic/Extension.lean#L432), [`Model.all_necessary_truths_good`](AxiologicalLogic/Extension.lean#L380) | proved | as in the text | All four models of the remark. |
| **Proposition 2.20** (Absence of Conflict and Completion) | [`Model.proposition_2_20_1`](AxiologicalLogic/Disjunction.lean#L389), [`Model.proposition_2_20_2`](AxiologicalLogic/Disjunction.lean#L409), [`proposition_2_20_3a`](AxiologicalLogic/Countermodels.lean#L316), [`proposition_2_20_3b`](AxiologicalLogic/Countermodels.lean#L407) | proved | as in the text |  |

### Chapter 3. Semantic meta-properties

| Item | Lean | Status | Proof | Remark |
|---|---|---|---|---|
| **Proposition 3.1** (Semantic Universal Non-Neutrality) | [`Model.proposition_3_1`](AxiologicalLogic/MetaProperties.lean#L21), [`Model.Intended.expressible_not_neutral`](AxiologicalLogic/Expressible.lean#L96) | proved | as in the text | The statement concerns the expressible propositions, as the text says. The values of the others are left open: such a proposition can be given any value, and so it can be neutral ([`Model.value_left_open`](AxiologicalLogic/Expressible.lean#L195), [`Model.neutrality_left_open`](AxiologicalLogic/Expressible.lean#L215)). |
| **Remark 3.2** (Universal Non-Neutrality and Its Philosophical Significance) | [`Model.condition_of_good`](AxiologicalLogic/MetaProperties.lean#L30), [`Model.nonneutral_of_dependence`](AxiologicalLogic/MetaProperties.lean#L35), [`Model.HasIdeal.good_iff_no_conflict`](AxiologicalLogic/Disjunction.lean#L469) | proved in part | as in the text | The three claims on models: (MV) makes conditions of goods good; where everything or its negation is necessary for a good, nothing is neutral; a formula is good iff it is compatible with every good. The rest is philosophy. |
| **Definition 3.3** (Local Peak Property) | [`Model.LPP`](AxiologicalLogic/MetaProperties.lean#L49), [`Model.LocalPeak`](AxiologicalLogic/MetaProperties.lean#L46) | definition | – | Read as a condition on *M*: the equivalence holds for every formula and every world. |
| **Theorem 3.4** (Exclusivity) | [`Model.theorem_3_4`](AxiologicalLogic/MetaProperties.lean#L58), [`Model.theorem_3_4'`](AxiologicalLogic/MetaProperties.lean#L63) | proved | as in the text |  |
| **Remark 3.5** | – | consequence | – | Of Theorem 3.4 and Proposition 3.13(2) and (4). |
| **Proposition 3.6** | [`Model.proposition_3_6_intended`](AxiologicalLogic/MetaProperties.lean#L74), [`Model.proposition_3_6`](AxiologicalLogic/MetaProperties.lean#L69), [`Model.proposition_3_6_needs_nonneutrality`](AxiologicalLogic/MetaProperties.lean#L79) | proved | as in the text | The proof uses only that no formula is neutral in *M*; without this the statement is false ([`Model.proposition_3_6_needs_nonneutrality`](AxiologicalLogic/MetaProperties.lean#L79)). |
| **Proposition 3.7** (Counterexample) | [`proposition_3_7`](AxiologicalLogic/Countermodels.lean#L459) | proved | as in the text | With the model of Proposition 3.13(4) and the numbers of the text. |
| **Lemma 3.8** | [`Model.lemma_3_8`](AxiologicalLogic/MetaProperties.lean#L85) | proved | as in the text |  |
| **Theorem 3.9** (Necessary Propositions Have Maximal Value) | [`Model.theorem_3_9`](AxiologicalLogic/MetaProperties.lean#L89) | proved | as in the text | The last sentence is Theorem 2.8. |
| **Theorem 3.10** (All Necessary Propositions Have Equal Value) | [`Model.theorem_3_10`](AxiologicalLogic/MetaProperties.lean#L93) | proved | as in the text |  |
| **Theorem 3.11** (Global Peak Property) | [`Model.theorem_3_11`](AxiologicalLogic/MetaProperties.lean#L97) | proved | as in the text |  |
| **Remark 3.12** | – | consequence | – | Of Theorems 3.9 and 3.11 and Proposition 3.13(2). |
| **Proposition 3.13** (Good Dominance and Peak Properties in Intended Models) | [`Model.proposition_3_13_1`](AxiologicalLogic/MetaProperties.lean#L107), [`Model.proposition_3_13_2`](AxiologicalLogic/MetaProperties.lean#L127), [`Model.proposition_3_13_2'`](AxiologicalLogic/MetaProperties.lean#L141), [`proposition_3_13_3_twoValued`](AxiologicalLogic/Countermodels.lean#L64), [`proposition_3_13_3_best`](AxiologicalLogic/Countermodels.lean#L69), [`proposition_3_13_4`](AxiologicalLogic/Countermodels.lean#L431) | proved | as in the text | Two theorems each for parts (2) and (3). |
| **Remark 3.14** (Comparison with Hansson's Definition) | – | consequence | – | Of Theorem 2.12, Proposition 3.13(1) and Theorem 3.11. What is said about Hansson is literature and was not checked. |
| **Lemma 3.15** | [`Model.lemma_3_15`](AxiologicalLogic/MetaProperties.lean#L220), [`Model.min_le_val_le_max`](AxiologicalLogic/MetaProperties.lean#L208), [`Model.MV.min_max_exist`](AxiologicalLogic/MetaProperties.lean#L212) | proved | as in the text | (MV) ensures that the minimum and the maximum exist; (DN) alone does not ([`min_max_need_not_exist`](AxiologicalLogic/SideClaims.lean#L144)). |
| **Theorem 3.16** (BPP) | [`Model.theorem_3_16`](AxiologicalLogic/MetaProperties.lean#L255) | proved | shorter | Direct: by (MV) *A*⟦φ⟧ is itself the least value in φ^⇒. |
| **Remark 3.17** | [`Model.remark_3_17`](AxiologicalLogic/MetaProperties.lean#L258) | proved | as in the text | The remark on worst realization needs that the sets in question are expressible, which the text assumes for its examples ([`worst_realization_violates_mv`](AxiologicalLogic/Countermodels.lean#L665)). |

### Chapter 4. Axiomatics

| Item | Lean | Status | Proof | Remark |
|---|---|---|---|---|
| **Theorem 4.1** (Contradictions Are Non-Neutral) | [`theorem_4_1`](AxiologicalLogic/Derivations.lean#L22), [`theorem_4_1_rule`](AxiologicalLogic/Derivations.lean#L33) | proved | as in the text | Proved as the schema ⊢ □¬φ → ¬η(φ), which Theorem 4.4 uses, and as the rule “if ⊢ □¬φ, then ⊢ ¬η(φ)”. |
| **Theorem 4.2** (Tautologies Are Non-Neutral) | [`theorem_4_2`](AxiologicalLogic/Derivations.lean#L38), [`theorem_4_2_rule`](AxiologicalLogic/Derivations.lean#L45) | proved | as in the text | As for Theorem 4.1: the schema is ⊢ □φ → ¬η(φ). |
| **Proposition 4.3** (Universal Non-Neutrality from BP) | [`proposition_4_3`](AxiologicalLogic/Derivations.lean#L70), [`nonneutral_of_compatible`](AxiologicalLogic/Derivations.lean#L52) | proved | as in the text | The hypothesis of the Lean theorem lists the axioms that the text names: BP, A3, CW, NW. |
| **Theorem 4.4** (Necessity Implies Goodness in AL) | [`theorem_4_4`](AxiologicalLogic/Derivations.lean#L82) | proved | as in the text | The axioms used are the trichotomy part of A1, A2, A3, BP, NW and ◇¬𝔤, as Remark 4.5 says. |
| **Remark 4.5** | [`nig_short`](AxiologicalLogic/Derivations.lean#L89) | proved | as in the text | The hypotheses of the Lean theorems for 4.1, 4.2 and 4.4 confirm the list of dependencies. The shorter derivation is [`nig_short`](AxiologicalLogic/Derivations.lean#L89). |
| **Theorem 4.6** (Non-Equivalence from Evaluative Difference) | [`theorem_4_6`](AxiologicalLogic/Derivations.lean#L100) | proved | shorter | A4 is not needed. |
| **Theorem 4.7** (De Morgan-Style Relations) | [`theorem_4_7`](AxiologicalLogic/Derivations.lean#L106) | proved | shorter | A4 is not needed. |
| **Theorem 4.8** (Iteration of δ) | [`theorem_4_8`](AxiologicalLogic/Derivations.lean#L117) | proved | as in the text |  |
| **Definition 4.9** (Designation Structure) | [`Designation`](AxiologicalLogic/Completeness.lean#L20), [`Designation.truthSet`](AxiologicalLogic/Completeness.lean#L33) | definition | – |  |
| **Lemma 4.10** (Designation Models) | [`Designation.model`](AxiologicalLogic/Completeness.lean#L79), [`lemma_4_10_1`](AxiologicalLogic/Completeness.lean#L112), [`lemma_4_10_2`](AxiologicalLogic/Completeness.lean#L117), [`lemma_4_10_2'`](AxiologicalLogic/Completeness.lean#L141), [`lemma_4_10_3`](AxiologicalLogic/Completeness.lean#L167) | proved | as in the text | The distinct objects, one for each subset of *W*, are given by an arbitrary bijection between the subsets of *W* and a type. That they are not formulas plays no role. |
| **Lemma 4.11** (Commutation with the Connectives) | [`lemma_4_11_1`](AxiologicalLogic/Derivations.lean#L139), [`lemma_4_11_1'`](AxiologicalLogic/Derivations.lean#L145), [`lemma_4_11_2`](AxiologicalLogic/Derivations.lean#L151), [`lemma_4_11_3`](AxiologicalLogic/Derivations.lean#L160) | proved | as in the text |  |
| **Theorem 4.12** (Strong Completeness) | [`theorem_4_12`](AxiologicalLogic/Completeness.lean#L454), [`theorem_4_12_countermodel`](AxiologicalLogic/Completeness.lean#L431), [`theorem_4_12_theorems`](AxiologicalLogic/Completeness.lean#L461), [`theorem_4_12_all_scales`](AxiologicalLogic/Completeness.lean#L469) | proved | as in the text | Lindenbaum's Lemma is proved with Zorn's Lemma instead of an enumeration. The theorem holds over every scale with two values; [`theorem_4_12_all_scales`](AxiologicalLogic/Completeness.lean#L469) quantifies over the scale as well. |
| **Remark 4.13** (The Operator ‘Actually’) | [`remark_4_13`](AxiologicalLogic/Completeness.lean#L585), [`satActually`](AxiologicalLogic/Completeness.lean#L546) | proved | as in the text | The step to models with one world is [`satActually_double`](AxiologicalLogic/Completeness.lean#L569). |

### Chapter 5. Incompleteness and the fact–value Gap

| Item | Lean | Status | Proof | Remark |
|---|---|---|---|---|
| **Definition 5.1** (Two Notions of Incompleteness) | [`NegClosed`](AxiologicalLogic/Incompleteness.lean#L23), [`NegationIncomplete`](AxiologicalLogic/Incompleteness.lean#L27), [`SemanticallyIncomplete`](AxiologicalLogic/Incompleteness.lean#L31) | definition | – |  |
| **Theorem 5.2** (The Gap) | [`theorem_5_2`](AxiologicalLogic/Incompleteness.lean#L84), [`gap_syntactic`](AxiologicalLogic/Incompleteness.lean#L74), [`gap_boxed`](AxiologicalLogic/Incompleteness.lean#L91), [`gap_boxed_disjunct`](AxiologicalLogic/Incompleteness.lean#L103), [`gap_values`](AxiologicalLogic/Incompleteness.lean#L120) | proved | as in the text |  |
| **Proposition 5.3** (The Gap with Neutrality) | [`Model.WeaklyIntended`](AxiologicalLogic/Incompleteness.lean#L155), [`proposition_5_3_1`](AxiologicalLogic/Incompleteness.lean#L177), [`proposition_5_3_2`](AxiologicalLogic/Incompleteness.lean#L248), [`proposition_5_3_2'`](AxiologicalLogic/Incompleteness.lean#L258) | proved | as in the text | Part (1) uses only (DN). Part (2) needs three values. |
| **Theorem 5.4** (Descriptive Premises) | [`theorem_5_4`](AxiologicalLogic/Incompleteness.lean#L398), [`theorem_5_4_neg`](AxiologicalLogic/Incompleteness.lean#L411) | proved | as in the text | [`theorem_5_4_neg`](AxiologicalLogic/Incompleteness.lean#L411) is the companion for ¬δ(φ). |
| **Corollary 5.5** (Descriptive Silence) | [`corollary_5_5`](AxiologicalLogic/Incompleteness.lean#L425) | proved | as in the text |  |
| **Corollary 5.6** (No Descriptive Definition) | [`corollary_5_6`](AxiologicalLogic/Incompleteness.lean#L438) | proved | as in the text |  |
| **Proposition 5.7** (Strict Extension) | [`ThEv`](AxiologicalLogic/Incompleteness.lean#L597), [`ThmEv`](AxiologicalLogic/Incompleteness.lean#L600), [`proposition_5_7_1`](AxiologicalLogic/Incompleteness.lean#L605), [`proposition_5_7_2`](AxiologicalLogic/Incompleteness.lean#L615) | proved | as in the text | Part (1) holds in every model. |
| **Lemma 5.8** (Link) | [`lemma_5_8`](AxiologicalLogic/Incompleteness.lean#L652) | proved | as in the text |  |
| **Definition 5.9** (Necessary Values) | – | not formalized | – | A philosophical conjecture. (NV1) and (NV2) speak of the genuine order of values, of all possible worlds and of all values, for which the framework has no formal counterpart. (NV3) is the hypothesis `M.Intended` of Proposition 5.10. |
| **Proposition 5.10** (Unprovable Evaluative Truths) | [`proposition_5_10`](AxiologicalLogic/Incompleteness.lean#L767) | proved | as in the text | Of NV only (NV3) is used, so the statement holds for every intended model. |
| **Definition 5.11** (Possible and Necessitarian Goods) | [`Frame.GoodOn`](AxiologicalLogic/Range.lean#L27), [`PossibleGood`](AxiologicalLogic/Range.lean#L109), [`NecessitarianGood`](AxiologicalLogic/Range.lean#L113) | definition | – |  |
| **Theorem 5.12** (Necessitarian Goods) | [`Frame.Follows`](AxiologicalLogic/Range.lean#L21), [`theorem_5_12_1`](AxiologicalLogic/Range.lean#L119), [`theorem_5_12_2`](AxiologicalLogic/Range.lean#L124), [`theorem_5_12_3`](AxiologicalLogic/Range.lean#L138) | proved | as in the text |  |
| **Proposition 5.13** (Value Gaps) | [`PartialDN`](AxiologicalLogic/Range.lean#L378), [`Gap`](AxiologicalLogic/Range.lean#L374), [`ValLT`](AxiologicalLogic/Range.lean#L363), [`proposition_5_13_1`](AxiologicalLogic/Range.lean#L401), [`proposition_5_13_2`](AxiologicalLogic/Range.lean#L410), [`proposition_5_13_3`](AxiologicalLogic/Range.lean#L414) | proved | as in the text | Only part (1) uses (DN). |
| **Lemma 5.14** | [`lemma_5_14`](AxiologicalLogic/Choice.lean#L25), [`lemma_5_14'`](AxiologicalLogic/Choice.lean#L35) | proved | as in the text |  |
| **Definition 5.15** (Choice Model) | [`ChoiceData`](AxiologicalLogic/Choice.lean#L237), [`ChoiceData.Basic`](AxiologicalLogic/Choice.lean#L249), [`ChoiceModel`](AxiologicalLogic/Choice.lean#L332) | definition | – | The candidates enter only through their index set *J*. That there are at least two is the hypothesis `Nontrivial J` where a proof needs it. |
| **Definition 5.16** (Infinitary Distribution) | [`ChoiceData.InfDist`](AxiologicalLogic/Choice.lean#L256) | definition | – |  |
| **Proposition 5.17** (One Good Choice) | [`proposition_5_17_1`](AxiologicalLogic/Choice.lean#L313), [`proposition_5_17_2`](AxiologicalLogic/Choice.lean#L321) | proved | (1) shorter, (2) as in the text | The first claim follows from (MV) alone. |
| **Proposition 5.18** (The Gap for Choices) | [`proposition_5_18`](AxiologicalLogic/Choice.lean#L484) | proved | as in the text |  |
| **Theorem 5.19** (Dependence on a Choice) | [`theorem_5_19_1`](AxiologicalLogic/Choice.lean#L528), [`theorem_5_19_2`](AxiologicalLogic/Choice.lean#L533) | proved | as in the text | Part (1) uses only IP and S5, as the text says. |
| **Proposition 5.20** (Idle Choice) | [`proposition_5_20`](AxiologicalLogic/Choice.lean#L572) | proved | as in the text | Uses only IP and S5, as the text says. |
| **Definition 5.21** (Choice Making) | [`ChoiceFormulas`](AxiologicalLogic/ChoiceMaking.lean#L56), [`ChoiceMaking`](AxiologicalLogic/ChoiceMaking.lean#L63), [`ChoiceMaking.GoodByChoice`](AxiologicalLogic/ChoiceMaking.lean#L147) | definition | – |  |
| **Theorem 5.22** (Platonic Conditionals) | [`NecGoodFml`](AxiologicalLogic/ChoiceMaking.lean#L86), [`PossGoodFml`](AxiologicalLogic/ChoiceMaking.lean#L91), [`theorem_5_22_1`](AxiologicalLogic/ChoiceMaking.lean#L176), [`theorem_5_22_2`](AxiologicalLogic/ChoiceMaking.lean#L187), [`theorem_5_22_3`](AxiologicalLogic/ChoiceMaking.lean#L194), [`theorem_5_22_4`](AxiologicalLogic/ChoiceMaking.lean#L211) | proved | as in the text | Part (4) uses that there are at least two choice formulas, as the text assumes. |
| **Definition 5.23** (Aggregation) | [`Judges`](AxiologicalLogic/Aggregation.lean#L22), [`Admissible`](AxiologicalLogic/Aggregation.lean#L25) | definition | – |  |
| **Lemma 5.24** (Complements) | [`lemma_5_24`](AxiologicalLogic/Aggregation.lean#L39) | proved | as in the text | Uses that there are at least two candidates, as the text assumes. |
| **Lemma 5.25** (Unions) | [`lemma_5_25`](AxiologicalLogic/Aggregation.lean#L57) | proved | as in the text |  |
| **Theorem 5.26** (One Evaluator Decides) | [`theorem_5_26`](AxiologicalLogic/Aggregation.lean#L83), [`theorem_5_26'`](AxiologicalLogic/Aggregation.lean#L116) | proved | as in the text | That *E* is not empty is not needed: with no evaluators no rule is admissible. |
| **Theorem 5.27** (Undefinability of Goodness) | [`Arith.Theory`](AxiologicalLogic/Arithmetic.lean#L507), [`theorem_5_27_replacement`](AxiologicalLogic/Undefinability.lean#L274), [`theorem_5_27`](AxiologicalLogic/Undefinability.lean#L260), [`theorem_5_27_formulas`](AxiologicalLogic/Undefinability.lean#L282), [`theorem_5_27_sentences`](AxiologicalLogic/Undefinability.lean#L293), [`sentences_not_enough`](AxiologicalLogic/Replacement.lean#L238), [`formulas_not_enough`](AxiologicalLogic/Replacement.lean#L273), [`Arith.diagonal_lemma`](AxiologicalLogic/Diagonal.lean#L773), [`ModalTheory.undefinability_from_diagonal`](AxiologicalLogic/Undefinability.lean#L167) | proved | as in the text | That the theory is closed under the replacement of provably equivalent formulas ([`theorem_5_27_replacement`](AxiologicalLogic/Undefinability.lean#L274)) matters only if *x* is in the scope of an operator in *G*. Without this assumption the theorem holds if the only such operator is □ and no quantifier outside its scope binds a variable in it ([`theorem_5_27_sentences`](AxiologicalLogic/Undefinability.lean#L293)); otherwise there are counterexamples ([`sentences_not_enough`](AxiologicalLogic/Replacement.lean#L238), [`formulas_not_enough`](AxiologicalLogic/Replacement.lean#L273)). The diagonal lemma, which the text cites, is proved here for formulas with operators and for an explicit Gödel numbering. |
| **Proposition 5.28** (No Necessary Liar for the Operator) | [`proposition_5_28_1`](AxiologicalLogic/Levels.lean#L432), [`proposition_5_28_2`](AxiologicalLogic/Levels.lean#L447) | proved | as in the text |  |
| **Proposition 5.29** (Descriptive Coextension) | [`proposition_5_29`](AxiologicalLogic/Incompleteness.lean#L855) | proved | as in the text | That ψ is descriptive is not used. |

## Table 2. Claims in the running text

Each row gives the claims in short form, not in the words of the paper. Numbered items are not repeated.

### Abstract and Chapter 1

| Claim | Lean | Status | Remark |
|---|---|---|---|
| Descriptive premises do not close the gap for δ(*p*) unless they entail □*p* or entail □¬*p*. | [`gap_closed_iff`](AxiologicalLogic/Incompleteness.lean#L419) | proved |  |
| The other formal claims of the abstract and of Chapter 1 are numbered statements: 2.12, 2.20, 3.1, 3.13, 3.16, 3.17, 4.12, 5.2, 5.5, 5.10, 5.12, 5.18, 5.22 and 5.27. | – | proved | That no proposition is neutral holds for the expressible propositions, as Section 3.1 says. |

### 2.1 Syntax and models

| Claim | Lean | Status | Remark |
|---|---|---|---|
| The clauses for ¬, ∨ and □; □φ holds at a world iff ⟦φ⟧ belongs to the intersection of all worlds. | [`Model.sat_neg`](AxiologicalLogic/Model.lean#L88), [`Model.sat_or`](AxiologicalLogic/Model.lean#L90), [`Model.sat_box`](AxiologicalLogic/Model.lean#L93), [`Model.sat_box_iff_mem_sInter`](AxiologicalLogic/Model.lean#L97) | proved | The first three hold by definition or by the conditions on worlds. |
| Each world contains exactly one of *p* and neg *p*, and no world is a proper subset of another. | [`Model.exactly_one_mem`](AxiologicalLogic/Model.lean#L164), [`Model.no_world_ssubset`](AxiologicalLogic/Model.lean#L169) | proved |  |
| At most ℵ₀ propositions of a model are expressible, and which ones are expressible depends on the interpretation. | [`Model.Expressible`](AxiologicalLogic/Expressible.lean#L32), [`Model.countable_expressible`](AxiologicalLogic/Expressible.lean#L231), [`Model.exists_not_expressible`](AxiologicalLogic/Expressible.lean#L236), [`expressible_depends_on_interp`](AxiologicalLogic/Expressible.lean#L285) | proved | In a model with uncountably many propositions some are not expressible. “Expressible” is relative to the interpretation of the model: under some interpretation every proposition is expressible ([`Model.expressible_under_some_interp`](AxiologicalLogic/Expressible.lean#L251)). |
| The conditions on intended models concern the expressible propositions, and they leave open which values the others have. | [`Model.intended_iff_expressible`](AxiologicalLogic/Expressible.lean#L81), [`Model.value_left_open`](AxiologicalLogic/Expressible.lean#L195), [`Model.neutrality_left_open`](AxiologicalLogic/Expressible.lean#L215) | proved | A proposition that is not expressible can be given any value; every formula still expresses the same proposition, with the same value, and holds at the same worlds. |
| A universal condition holds for all propositions iff it holds for the expressible ones under every interpretation. | [`Model.forall_iff_forall_interp`](AxiologicalLogic/Expressible.lean#L257), [`Model.conditions_iff_forall_interp`](AxiologicalLogic/Expressible.lean#L263), [`Model.no_neutral_iff_forall_interp`](AxiologicalLogic/Expressible.lean#L276) | proved | Not in the text. It says how far generalization over formulas can state a condition on all propositions. |
| Logically related and logically independent formulas; the four formulas in the definition hold at every world or at none. | [`Model.Related`](AxiologicalLogic/Model.lean#L181), [`Model.Independent`](AxiologicalLogic/Model.lean#L186), [`Model.related_iff`](AxiologicalLogic/Model.lean#L195), [`Model.box_all_or_none`](AxiologicalLogic/Model.lean#L190) | definition | With the equivalences that the text uses. |

### 2.2 The value function

| Claim | Lean | Status | Remark |
|---|---|---|---|
| A well-ordered scale embeds into the ordinals, and a countable scale into [0, 1]. | [`scale_in_ordinals_iff`](AxiologicalLogic/SideClaims.lean#L377), [`countable_scale_in_unit_interval`](AxiologicalLogic/SideClaims.lean#L372), [`integers_not_in_ordinals`](AxiologicalLogic/SideClaims.lean#L388), [`large_scale_not_in_unit_interval`](AxiologicalLogic/SideClaims.lean#L394) | proved | The conditions are needed: the integers do not embed into the ordinals, and a well-order with more members than there are real numbers does not embed into [0, 1]. |
| Locally and globally constrained valuations. | [`FixesOrder`](AxiologicalLogic/Countermodels.lean#L129), [`LocallyConstrained`](AxiologicalLogic/Countermodels.lean#L135), [`GloballyConstrained`](AxiologicalLogic/Countermodels.lean#L140) | definition | “Entailed by the axioms” is read as “true in all intended models”. |
| The valuations of intended models are locally, not globally, constrained. | [`locally_not_globally_constrained`](AxiologicalLogic/Countermodels.lean#L178), [`locallyConstrained_strict`](AxiologicalLogic/Countermodels.lean#L172), [`locallyConstrained_iff`](AxiologicalLogic/Countermodels.lean#L185), [`locallyConstrained_iff_not_globally`](AxiologicalLogic/Countermodels.lean#L197) | proved | Without the condition that one member of the fragment be more valuable than another, “locally constrained” would mean the same as “not globally constrained” whatever the axioms are ([`locallyConstrained_iff`](AxiologicalLogic/Countermodels.lean#L185)). With it the two still coincide for AL, but because the axioms make ⊤ more valuable than ¬⊤. |

### 2.2.1 World-independence

| Claim | Lean | Status | Remark |
|---|---|---|---|
| Evaluative formulas hold at every world or at none. | [`Model.evaluative_all_or_none`](AxiologicalLogic/Model.lean#L236) | proved |  |
| Best realization by suprema in infinite models; the best-realization value as a supremum of world-relative values. | [`sup_realization`](AxiologicalLogic/Countermodels.lean#L539), [`best_eq_sup_of_local`](AxiologicalLogic/Intensional.lean#L294) | proved |  |
| Worst realization violates Distribution and condition 1 of Section 2.4.2. | [`worst_realization_fails`](AxiologicalLogic/Countermodels.lean#L608), [`worst_realization_fails_formulas`](AxiologicalLogic/Countermodels.lean#L636) | proved | For at least three worlds and a unique worst world, as the text says. The clauses are conditions on formulas, so the propositions in question must be expressible; the text assumes this for its examples. |

### 2.3 Evaluative operators

| Claim | Lean | Status | Remark |
|---|---|---|---|
| The clauses for δ, ε and η; good, evil and neutral in a model. | [`Model.sat_good`](AxiologicalLogic/Model.lean#L101), [`Model.sat_evil`](AxiologicalLogic/Model.lean#L104), [`Model.sat_neut`](AxiologicalLogic/Model.lean#L107), [`Model.Good`](AxiologicalLogic/Principles.lean#L23), [`Model.Evil`](AxiologicalLogic/Principles.lean#L26), [`Model.Neutral`](AxiologicalLogic/Principles.lean#L29), [`Model.DN`](AxiologicalLogic/Principles.lean#L20) | definition | The clauses hold by definition. |
| Trichotomy and exclusivity. | [`Model.trichotomy`](AxiologicalLogic/Principles.lean#L67), [`Model.status_exclusive`](AxiologicalLogic/Principles.lean#L75) | proved | In every model. |
| With (DN), ε(φ) and δ(¬φ) are equivalent; (DN) does not follow from the clauses; without it φ and ¬φ can both be good. | [`Model.DN.sat_evil_iff`](AxiologicalLogic/Principles.lean#L98), [`Model.both_good_of_lt`](AxiologicalLogic/Principles.lean#L116), [`without_dn`](AxiologicalLogic/SideClaims.lean#L97) | proved | The model without (DN) needs three values. |
| (DN) does not require that ¬¬φ and φ express the same proposition. | [`dn_without_identity`](AxiologicalLogic/SideClaims.lean#L87) | proved |  |
| (MV) gives necessarily equivalent formulas the same value. | [`Model.MV.val_eq`](AxiologicalLogic/Principles.lean#L120) | proved |  |
| Distribution fails for the factive operator δ(φ) ∧ φ. | [`Fml.factive`](AxiologicalLogic/SideClaims.lean#L229), [`sat_factive`](AxiologicalLogic/SideClaims.lean#L232), [`factive_distribution_fails`](AxiologicalLogic/SideClaims.lean#L239), [`factive_example`](AxiologicalLogic/SideClaims.lean#L249) | proved | The situation that the text supposes occurs in every intended model. |

### 2.4 Necessitation

| Claim | Lean | Status | Remark |
|---|---|---|---|
| None of the three principles follows from the other two. | [`Model.only_nonDegeneracy_fails`](AxiologicalLogic/Principles.lean#L258), [`Model.only_commonConditions_fails`](AxiologicalLogic/Principles.lean#L265), [`Model.only_noNecessaryEvil_fails`](AxiologicalLogic/Principles.lean#L327), [`three_principles_independent`](AxiologicalLogic/SideClaims.lean#L166) | proved | With models of the kinds that the text describes. |
| Figure 1: if a necessary truth is neutral, everything is, by Common Conditions; the model *M*₃. | [`Model.neutrality_spreads`](AxiologicalLogic/Principles.lean#L215), [`modelThree_weakly`](AxiologicalLogic/Incompleteness.lean#L230), [`modelThree_neutral`](AxiologicalLogic/Incompleteness.lean#L240) | proved |  |
| (MV) puts the values of all formulas between those of ¬φ and φ, for a necessary φ. | [`Model.MV.bounds`](AxiologicalLogic/Principles.lean#L153) | proved |  |
| Given (DN), Common Conditions concerns necessary truths only. | [`Model.commonCondition_is_necessary`](AxiologicalLogic/Principles.lean#L223) | proved |  |
| Given Common Conditions and No Necessary Evil: all necessary truths are good iff some is iff something is good iff Non-Degeneracy holds. | [`Model.one_good_necessary_truth_is_enough`](AxiologicalLogic/Principles.lean#L234) | proved | With (DN). |
| If φ is good, ◇δ(φ) holds at every world; given (MV), whatever follows from a good is good; it is good that goodness is exemplified. | [`Model.valid_dia_good`](AxiologicalLogic/Principles.lean#L244), [`Model.MV.good_of_imp`](AxiologicalLogic/Principles.lean#L247), [`good_that_goodness_is_exemplified`](AxiologicalLogic/SideClaims.lean#L266) | proved | The last claim is for propositions, as in the text. |
| No Necessary Evil excludes an evil that every good requires; that no good requires an evil says that no two goods are incompatible. | [`Model.no_evil_required_by_all_goods`](AxiologicalLogic/Principles.lean#L190), [`Model.no_good_requires_evil_iff`](AxiologicalLogic/Principles.lean#L201) | proved | With (DN). |

### 2.4.1 Negation

| Claim | Lean | Status | Remark |
|---|---|---|---|
| The three clauses for δ, ε and η of a negation. | [`Model.sat_neg_good`](AxiologicalLogic/Principles.lean#L81), [`Model.sat_neg_evil`](AxiologicalLogic/Principles.lean#L86), [`Model.sat_neg_neut`](AxiologicalLogic/Principles.lean#L91) | proved | With (DN). |

### 2.4.2 Disjunction

| Claim | Lean | Status | Remark |
|---|---|---|---|
| Conditions 1 to 3, read as conditions on a model. | [`Model.Condition1`](AxiologicalLogic/Disjunction.lean#L34), [`Model.Condition2`](AxiologicalLogic/Disjunction.lean#L38), [`Model.Condition3`](AxiologicalLogic/Disjunction.lean#L41) | definition |  |
| Conditions 1 to 3 are necessary for the clauses, condition 2 in models that satisfy Non-Degeneracy. | [`Model.condition1_of_clauses`](AxiologicalLogic/Disjunction.lean#L75), [`Model.condition2_of_clauses`](AxiologicalLogic/Disjunction.lean#L81), [`Model.condition3`](AxiologicalLogic/Disjunction.lean#L63), [`Model.condition2_fails_of_degenerate`](AxiologicalLogic/Disjunction.lean#L95) | proved | In a model in which everything is neutral both clauses hold and condition 2 fails. |
| The table of statuses for φ ∨ ψ. | [`Model.status_table`](AxiologicalLogic/Disjunction.lean#L109) | proved | All nine entries. |
| After Theorem 2.14: it costs nothing to assume that every proposition is expressible, because the expressible propositions are closed under the operations of *M*; and if *W* contains every possible world, the ideal is realized in *M*. | [`Model.Expressible.closed`](AxiologicalLogic/Expressible.lean#L44), [`Model.restrict_equivalent`](AxiologicalLogic/Extension.lean#L244), [`Model.ideal_realized_of_all_worlds`](AxiologicalLogic/Extension.lean#L188) | proved |  |

### 2.5 Intended models

| Claim | Lean | Status | Remark |
|---|---|---|---|
| Every intended model satisfies Necessity Implies Goodness and the three principles; the definition may require Necessity Implies Goodness in place of Non-Degeneracy. | [`Model.Intended.nig`](AxiologicalLogic/Disjunction.lean#L287), [`Model.Intended.principles`](AxiologicalLogic/Disjunction.lean#L293), [`Model.intended_iff`](AxiologicalLogic/Disjunction.lean#L298) | proved | (DN) may be left out as well, because (MV) implies it. |
| Two-valued and best-realization models with contingent 𝔤 are intended; the ideal-world extension preserves (MV) and intendedness. | [`twoValued_intended`](AxiologicalLogic/Countermodels.lean#L59), [`best_intended`](AxiologicalLogic/Intensional.lean#L287), [`Model.extend_mv`](AxiologicalLogic/Extension.lean#L171), [`Model.extend_intended`](AxiologicalLogic/Extension.lean#L176) | proved |  |
| A model is intended iff it satisfies (MV), (NC) and (CO) and 𝔤 is contingent in it. | [`Model.intended_iff_nc_co`](AxiologicalLogic/Disjunction.lean#L434) | proved |  |
| Remarks on (NC) and (CO): No Necessary Evil is (NC) for one formula; what (CO) yields; three formulas suffice for (NC). | [`Model.noNecessaryEvil_iff_ncle_one`](AxiologicalLogic/Disjunction.lean#L445), [`Model.nig_of_co`](AxiologicalLogic/Disjunction.lean#L460), [`Model.nig_and_distribution_of_ncle`](AxiologicalLogic/Disjunction.lean#L362), [`Model.nc_iff_no_three_conflict`](AxiologicalLogic/Disjunction.lean#L482) | proved | With (DN) or (MV) as the text says. |
| Definition 2.18 with its conditions required of all propositions. | [`Model.PIntended`](AxiologicalLogic/Choice.lean#L672), [`complete_all_propositions`](AxiologicalLogic/Choice.lean#L718) | proved | Not in the text. AL has the same theorems, and the same consequences from premises, for this narrower class. |

### 3.1 Nothing is neutral

| Claim | Lean | Status | Remark |
|---|---|---|---|
| Conditions 1 to 3 do not exclude neutral propositions: four worlds and cardinality. | [`four_worlds_cardinality`](AxiologicalLogic/Countermodels.lean#L679) | proved |  |
| (MV) is not used in Proposition 3.1. | [`Model.nonneutral_without_mv`](AxiologicalLogic/MetaProperties.lean#L26) | proved |  |
| After Proposition 3.1: the claim concerns the propositions that are expressible by formulas; Definition 2.18 places no condition on the others. | [`Model.Intended.expressible_not_neutral`](AxiologicalLogic/Expressible.lean#L96), [`unexpressed_neutral_proposition`](AxiologicalLogic/SideClaims.lean#L190), [`Model.PIntended.not_neutral`](AxiologicalLogic/Choice.lean#L708) | proved | An intended model can have a neutral proposition that is not expressible. Nothing would be neutral if Definition 2.18 required its conditions of all propositions. |

### 3.2 Peak properties

| Claim | Lean | Status | Remark |
|---|---|---|---|
| Worst realization violates (MV) as soon as two worlds differ in value. | [`worst_realization_not_mono`](AxiologicalLogic/Countermodels.lean#L654), [`worst_realization_violates_mv`](AxiologicalLogic/Countermodels.lean#L665) | proved | For propositions as stated; for formulas if the sets in question are expressible, as the text assumes for its examples. |
| In an intended model on sets of worlds with ideal world *w*\*, LPP holds iff {*w*\*} has the value of *W*. | [`lpp_iff_singleton_value`](AxiologicalLogic/Countermodels.lean#L698) | proved | If every set of worlds is expressible, as the text assumes there. |

### 3.3.1 Good dominance

| Claim | Lean | Status | Remark |
|---|---|---|---|
| In intended models δ satisfies positivity. | [`Model.positivity`](AxiologicalLogic/MetaProperties.lean#L147) | proved | What Hansson says about it was not checked. |

### 3.4 Strict implication

| Claim | Lean | Status | Remark |
|---|---|---|---|
| The biconditional with strict implication is inconsistent; edge cases 1 to 3. | [`Model.strict_biconditional_inconsistent`](AxiologicalLogic/MetaProperties.lean#L155), [`Model.edge_case_1`](AxiologicalLogic/MetaProperties.lean#L171), [`Model.edge_case_2`](AxiologicalLogic/MetaProperties.lean#L175), [`Model.edge_case_3`](AxiologicalLogic/MetaProperties.lean#L181) | proved |  |

### 3.4.1 The Benatar–Plantinga Principle

| Claim | Lean | Status | Remark |
|---|---|---|---|
| φ^⇒, minimum and maximum. | [`Model.conseq`](AxiologicalLogic/MetaProperties.lean#L191), [`Model.IsMin`](AxiologicalLogic/MetaProperties.lean#L196), [`Model.IsMax`](AxiologicalLogic/MetaProperties.lean#L201) | definition | min(Γ) and max(Γ) are values, and the definition says of which values this holds. A definition of the form “min(Γ) = *A*⟦φ⟧ iff φ ∈ Γ and …” cannot hold for every formula φ ([`Model.literal_min_max_definition_fails`](AxiologicalLogic/MetaProperties.lean#L230)). |
| An evil proposition is no local peak; ⊥ is related to every formula and is a peak in no full set; its value is the least. | [`Model.evil_not_localPeak`](AxiologicalLogic/MetaProperties.lean#L263), [`Model.bot_related`](AxiologicalLogic/MetaProperties.lean#L267), [`Model.bot_no_peak`](AxiologicalLogic/MetaProperties.lean#L272), [`Model.bot_isMin`](AxiologicalLogic/MetaProperties.lean#L277) | proved |  |
| Against averaging. | [`Model.against_averaging`](AxiologicalLogic/MetaProperties.lean#L284) | proved |  |
| Against the maximum. | [`Model.against_maximum`](AxiologicalLogic/MetaProperties.lean#L290), [`Model.against_maximum'`](AxiologicalLogic/MetaProperties.lean#L299), [`Model.maximum_iff_antitone`](AxiologicalLogic/MetaProperties.lean#L304) | proved | The step max(φ^⇒) = *A*⟦⊤⟧ uses (MV). Without (MV) the maximum principle still contradicts Necessity Implies Goodness. |
| (MV) in place of Common Conditions and No Necessary Evil changes no theorem. | [`complete_principles`](AxiologicalLogic/Completeness.lean#L490) | proved | Also for consequence from premises. |

### 3.4.2 Philosophical significance

| Claim | Lean | Status | Remark |
|---|---|---|---|
| In best-realization models the value of a proposition is the least among its necessary conditions and the greatest among its realizations. | [`best_min_and_max`](AxiologicalLogic/Intensional.lean#L343) | proved |  |
| δ(φ → ψ) iff δ(¬φ) or δ(ψ); the alternative clause holds iff the formulas have just two values. | [`Model.good_imp_iff`](AxiologicalLogic/MetaProperties.lean#L313), [`Model.alternative_iff_two_values`](AxiologicalLogic/MetaProperties.lean#L319) | proved | In intended models. |
| An implication from an evil to a lesser evil is good; whatever requires an evil is evil. | [`Model.evil_imp_good`](AxiologicalLogic/MetaProperties.lean#L349), [`Model.evil_of_requires_evil`](AxiologicalLogic/MetaProperties.lean#L353) | proved |  |

### 3.5 Domains

| Claim | Lean | Status | Remark |
|---|---|---|---|
| Monotone aggregation; Pareto dominance is not total; each domain satisfies Distribution; the sum of three domains gives the majority model. | [`monotone_aggregation`](AxiologicalLogic/Countermodels.lean#L727), [`pareto_not_total`](AxiologicalLogic/Countermodels.lean#L732), [`domain_distribution`](AxiologicalLogic/Countermodels.lean#L742), [`domainSum_lt_iff`](AxiologicalLogic/Countermodels.lean#L747), [`domainSum_majority`](AxiologicalLogic/Countermodels.lean#L754) | proved |  |

### 4.1 Core axioms

| Claim | Lean | Status | Remark |
|---|---|---|---|
| An axiom 𝔤 ∧ ◇¬𝔤 would be inconsistent with necessitation. | [`strong_witness_inconsistent`](AxiologicalLogic/Derivations.lean#L184) | proved |  |
| The converse of DISJ-SEM follows from MONO; DISJ-SEM does not follow from the other axioms. | [`disj_converse`](AxiologicalLogic/Derivations.lean#L205), [`majority_other_axioms`](AxiologicalLogic/Soundness.lean#L235), [`disj_independent`](AxiologicalLogic/Soundness.lean#L245) | proved | In the majority model {*w*₁} and {*w*₂} must be expressible, as the text assumes for its examples; an arbitrary interpretation does not suffice. |

### 4.2 and 4.3 Semantic conditions, backward propagation

| Claim | Lean | Status | Remark |
|---|---|---|---|
| Given (MV), Non-Degeneracy and Necessity Implies Goodness are equivalent. | [`Model.MV.nonDegeneracy_iff`](AxiologicalLogic/Principles.lean#L176) | proved |  |
| If φ and ¬φ both imply ψ necessarily, ψ is necessary, so BP is silent about tautologies. | [`symmetric_implication`](AxiologicalLogic/Derivations.lean#L197) | proved |  |
| BP yields Common Conditions, but not conversely. | [`Model.commonConditions_of_BP`](AxiologicalLogic/Soundness.lean#L204), [`pairGood_model`](AxiologicalLogic/Soundness.lean#L288) | proved | With (DN). |

### 4.5 Independence Property

| Claim | Lean | Status | Remark |
|---|---|---|---|
| IP is valid in every model and independent of the other axioms. | [`Model.valid_IP`](AxiologicalLogic/Soundness.lean#L140), [`satD`](AxiologicalLogic/Soundness.lean#L354), [`satD_valuation`](AxiologicalLogic/Soundness.lean#L372), [`satD_other_axioms`](AxiologicalLogic/Soundness.lean#L384), [`ip_independent`](AxiologicalLogic/Soundness.lean#L436) | proved | With the structure of the text, which arises from a world-relative valuation. |
| CIP for δ is a weakening of IP; CIP for ε follows from IP and A4. | [`cip_of_ip`](AxiologicalLogic/Derivations.lean#L213) | proved |  |

### 4.6 Soundness

| Claim | Lean | Status | Remark |
|---|---|---|---|
| Each axiom schema is valid in intended models. | [`Model.valid_A1t`](AxiologicalLogic/Soundness.lean#L74), [`Model.valid_A1e`](AxiologicalLogic/Soundness.lean#L79), [`Model.valid_A2_iff`](AxiologicalLogic/Soundness.lean#L84), [`Model.valid_A3`](AxiologicalLogic/Soundness.lean#L94), [`Model.valid_A4`](AxiologicalLogic/Soundness.lean#L98), [`Model.valid_BP`](AxiologicalLogic/Soundness.lean#L102), [`Model.valid_CW_iff`](AxiologicalLogic/Soundness.lean#L107), [`Model.valid_NW_iff`](AxiologicalLogic/Soundness.lean#L113), [`Model.valid_DISJ_iff`](AxiologicalLogic/Soundness.lean#L133), [`Model.valid_EXT`](AxiologicalLogic/Soundness.lean#L125), [`Model.valid_MONO`](AxiologicalLogic/Soundness.lean#L119), [`Model.valid_CIPd`](AxiologicalLogic/Soundness.lean#L143), [`Model.valid_CIPe`](AxiologicalLogic/Soundness.lean#L147) | proved | For each schema the hypothesis that it needs, often as an equivalence. |
| The soundness theorem, also from premises. | [`Model.soundness`](AxiologicalLogic/Soundness.lean#L187), [`Model.soundness_derives`](AxiologicalLogic/Soundness.lean#L191), [`Model.HasIdeal.valid_axioms`](AxiologicalLogic/Soundness.lean#L176), [`Model.HasIdeal.bp_cases`](AxiologicalLogic/Soundness.lean#L197) | proved | (MV) is not needed for it, as the text says after Theorem 4.12. |
| A3 is true in every model, by (DN) and the symmetry of equality. | [`Model.valid_A3`](AxiologicalLogic/Soundness.lean#L94), [`a3_fails_without_dn`](AxiologicalLogic/SideClaims.lean#L120) | proved | The symmetry of equality alone is not enough. |
| The list of axioms is not minimal; seven schemata suffice; A3 follows from EXT, A1 and A4; BP is independent without DISJ-SEM. | [`seven_suffice`](AxiologicalLogic/Derivations.lean#L225), [`a3_of_ext`](AxiologicalLogic/Derivations.lean#L275), [`bp_independent`](AxiologicalLogic/Soundness.lean#L333) | proved |  |

### 4.7 Completeness

| Claim | Lean | Status | Remark |
|---|---|---|---|
| Derivation, consistency, maximal consistent sets, Lindenbaum's Lemma. | [`Prov`](AxiologicalLogic/ProofSystem.lean#L64), [`Derives`](AxiologicalLogic/ProofSystem.lean#L261), [`Consistent`](AxiologicalLogic/ProofSystem.lean#L265), [`MaxConsistent`](AxiologicalLogic/ProofSystem.lean#L268), [`lindenbaum`](AxiologicalLogic/Completeness.lean#L214) | definition | The lemma is proved. |
| AL is complete for designation models; for the definition with the two weaker principles; and for the definition with LPP added. | [`complete_designation`](AxiologicalLogic/Completeness.lean#L480), [`complete_principles`](AxiologicalLogic/Completeness.lean#L490), [`complete_lpp`](AxiologicalLogic/Completeness.lean#L502), [`Designation.model_lpp`](AxiologicalLogic/Completeness.lean#L184) | proved |  |
| Global consequence reduces to local consequence. | [`global_consequence`](AxiologicalLogic/Completeness.lean#L511) | proved |  |
| AL is consistent; the step to one world in Remark 4.13. | [`AL_consistent`](AxiologicalLogic/Completeness.lean#L526), [`satActually_double`](AxiologicalLogic/Completeness.lean#L569) | proved |  |

### 5.1 Negation and semantic incompleteness

| Claim | Lean | Status | Remark |
|---|---|---|---|
| AL proves neither *p* nor ¬*p*; negation incompleteness is trivial for all formulas and holds for evaluative formulas. | [`not_thm_var`](AxiologicalLogic/Incompleteness.lean#L61), [`Lev`](AxiologicalLogic/Incompleteness.lean#L38), [`negationIncomplete_univ`](AxiologicalLogic/Incompleteness.lean#L67), [`negationIncomplete_Lev`](AxiologicalLogic/Incompleteness.lean#L143) | proved |  |
| AL is semantically complete relative to its intended models, and incomplete relative to each one alone. | [`not_semanticallyIncomplete`](AxiologicalLogic/Incompleteness.lean#L148), [`semanticallyIncomplete_single`](AxiologicalLogic/Incompleteness.lean#L627) | proved |  |

### 5.2.1 The Gap

| Claim | Lean | Status | Remark |
|---|---|---|---|
| δ(φ) ∨ δ(¬φ) does not need DISJ-SEM; every intended model makes exactly one of the two true. | [`gap_disjunction_without_DISJ`](AxiologicalLogic/Incompleteness.lean#L94), [`exactly_one_good`](AxiologicalLogic/Incompleteness.lean#L109) | proved |  |
| Weakly intended models: which axioms are valid in them; what the weaker system proves; AL is not sound for them. | [`weakly_valid_axioms`](AxiologicalLogic/Incompleteness.lean#L285), [`weak_system`](AxiologicalLogic/Incompleteness.lean#L305), [`not_sound_for_weakly`](AxiologicalLogic/Incompleteness.lean#L320), [`BP_fails_weakly`](AxiologicalLogic/Incompleteness.lean#L338) | proved | BP, too, fails in some weakly intended model. |

### 5.2.2 Descriptive premises

| Claim | Lean | Status | Remark |
|---|---|---|---|
| The gap for the operator “actually”. | [`actually_gap`](AxiologicalLogic/Incompleteness.lean#L496), [`actually_settled`](AxiologicalLogic/Incompleteness.lean#L489) | proved |  |
| Complete descriptive information leaves δ(φ) open for every contingent φ. | [`complete_description`](AxiologicalLogic/Incompleteness.lean#L471) | proved |  |
| The same over weakly intended models; η(φ) does not follow either. | [`weakly_descriptive_premises`](AxiologicalLogic/Incompleteness.lean#L537), [`weakly_no_neutral_consequence`](AxiologicalLogic/Incompleteness.lean#L553) | proved |  |
| The two qualifications of the no-ought-from-is claim; Figure 3. | [`first_qualification`](AxiologicalLogic/Incompleteness.lean#L569), [`second_qualification`](AxiologicalLogic/Incompleteness.lean#L584), [`figure_worlds_valuations`](AxiologicalLogic/Incompleteness.lean#L840) | proved |  |

### 5.3 and 5.4 Theories of models, the Link

| Claim | Lean | Status | Remark |
|---|---|---|---|
| The formulas valid in an intended model strictly include the theorems; 𝔤 is undecided; the pattern occurs with □ as well. | [`theorems_ssubset_valid`](AxiologicalLogic/Incompleteness.lean#L622), [`wit_undecided`](AxiologicalLogic/Incompleteness.lean#L633), [`box_pattern`](AxiologicalLogic/Incompleteness.lean#L639) | proved |  |
| The Link applied: each intended model validates an evaluative formula that AL does not prove, and the formula changes with the model. | [`link_application`](AxiologicalLogic/Incompleteness.lean#L665), [`soft_link_1`](AxiologicalLogic/Incompleteness.lean#L675) | proved |  |
| The set of formulas valid in *M*₁ is decidable and complete for evaluative formulas. | [`evalOne`](AxiologicalLogic/Incompleteness.lean#L688), [`evalOne_spec`](AxiologicalLogic/Incompleteness.lean#L708), [`modelOne_valid_iff`](AxiologicalLogic/Incompleteness.lean#L741), [`modelOne_theory`](AxiologicalLogic/Incompleteness.lean#L750) | proved | Decidability is shown by a recursive function with Boolean values, not in a formal theory of computability. |

### 5.5.2 Necessitarian goods

| Claim | Lean | Status | Remark |
|---|---|---|---|
| ◇δ(φ), δ(φ) and □δ(φ) are equivalent in AL. | [`good_rigid`](AxiologicalLogic/Range.lean#L344) | proved |  |
| The object-language form of Theorem 5.12(1), and the example with three formulas. | [`theorem_5_12_1_object`](AxiologicalLogic/Range.lean#L326), [`three_possible_goods`](AxiologicalLogic/Range.lean#L339) | proved | Uses only MONO. |
| What follows from a proposition and from its negation is necessary; all possible goods at once leave only the necessary propositions; a range with one member. | [`follows_from_both_iff`](AxiologicalLogic/Range.lean#L159), [`all_possible_goods`](AxiologicalLogic/Range.lean#L174), [`one_member_range`](AxiologicalLogic/Range.lean#L184), [`necessary_necessitarianGood`](AxiologicalLogic/Range.lean#L168) | proved | “All possible goods at once” supposes that something is a possible good, as the context does. |
| The valuation *B* of the range: (MV), statuses, neutrality, the example with *M*₁ and *M*₂, loss of Distribution. | [`rangeValue`](AxiologicalLogic/Range.lean#L213), [`rangeValue_mv`](AxiologicalLogic/Range.lean#L228), [`rangeValue_status`](AxiologicalLogic/Range.lean#L253), [`rangeValue_neutral`](AxiologicalLogic/Range.lean#L270), [`rangeValue_gap_models`](AxiologicalLogic/Range.lean#L286), [`distribution_given_up`](AxiologicalLogic/Range.lean#L199) | proved |  |
| If all ideals are realized, the necessitarian goods are the propositions that belong to all of them. | [`necessitarian_of_ideals`](AxiologicalLogic/Range.lean#L193) | proved |  |

### 5.5.3 Every proposition has a value

| Claim | Lean | Status | Remark |
|---|---|---|---|
| Value gaps violate good dominance. | [`dominance_fails_at_gap`](AxiologicalLogic/Range.lean#L420) | proved |  |
| The weaker principle of a shared good part excludes gaps only on a further assumption. | [`shared_good_part`](AxiologicalLogic/Range.lean#L490), [`shared_good_part_excludes_gaps`](AxiologicalLogic/Range.lean#L498), [`shared_good_part_allows_gaps`](AxiologicalLogic/SideClaims.lean#L293) | proved | Both directions, with a model in which the principle holds and a gap exists. |
| The two ways to admit gaps. | [`vacuous_comparisons`](AxiologicalLogic/Range.lean#L428), [`restricted_principles_consistent`](AxiologicalLogic/Range.lean#L437) | proved |  |

### 5.5.4 Choices in the object language

| Claim | Lean | Status | Remark |
|---|---|---|---|
| A statement of verdicts is good iff it is true; exactly one convention is good; the gap returns. | [`verdicts_endorsed`](AxiologicalLogic/Choice.lean#L39), [`exactly_one_convention_good`](AxiologicalLogic/Choice.lean#L60), [`convention_gap_returns`](AxiologicalLogic/Choice.lean#L71) | proved |  |

### 5.5.5 Choice propositions

| Claim | Lean | Status | Remark |
|---|---|---|---|
| Finite families satisfy Infinitary Distribution; without it there may be no good choice. | [`ChoiceData.infDist_of_finite`](AxiologicalLogic/Choice.lean#L304), [`no_good_choice`](AxiologicalLogic/Choice.lean#L372) | proved |  |
| Every choice is good on some valuation of the range, and none is a necessitarian good. | [`choice_quantifiers`](AxiologicalLogic/Choice.lean#L494) | proved |  |
| The good propositions are the members of the world of the good choice. | [`ChoiceData.good_iff_mem`](AxiologicalLogic/Choice.lean#L275) | proved | Uses only (MV). |

### 5.5.6 Contingent choice

| Claim | Lean | Status | Remark |
|---|---|---|---|
| Theorem 5.19(1) holds in every model and for all propositions; if goodness depends on a contingent choice, nothing is good. | [`dependence_in_every_model`](AxiologicalLogic/Choice.lean#L540), [`dependence_for_propositions`](AxiologicalLogic/Choice.lean#L546), [`contingent_choice_no_goods`](AxiologicalLogic/Choice.lean#L552), [`contingentism_excluded`](AxiologicalLogic/Choice.lean#L558) | proved |  |
| Contingent self-endorsement violates VI; no two candidates tie; a tie violates the constraints. | [`no_contingent_self_endorsement`](AxiologicalLogic/Choice.lean#L565), [`no_tie`](AxiologicalLogic/Choice.lean#L598), [`tie_violates`](AxiologicalLogic/Choice.lean#L608) | proved |  |

### 5.5.7 Choice making

| Claim | Lean | Status | Remark |
|---|---|---|---|
| Proposition 5.20 holds in every model; the facts do not determine the choice making; the models share propositions and worlds. | [`idle_choice_in_every_model`](AxiologicalLogic/Choice.lean#L579), [`ChoiceMaking.exists_choiceMaking`](AxiologicalLogic/ChoiceMaking.lean#L165), [`same_proposition`](AxiologicalLogic/ChoiceMaking.lean#L78) | proved |  |
| Goodness by choice: all axioms but IP; the collapse; its relation to platonic conditionals. | [`ChoiceMaking.choice_goodByChoice`](AxiologicalLogic/ChoiceMaking.lean#L218), [`ChoiceMaking.goodByChoice_axioms`](AxiologicalLogic/ChoiceMaking.lean#L240), [`ChoiceMaking.goodByChoice_violates_IP`](AxiologicalLogic/ChoiceMaking.lean#L261), [`ChoiceMaking.collapse`](AxiologicalLogic/ChoiceMaking.lean#L312), [`ChoiceMaking.goodByChoice_iff_platonic`](AxiologicalLogic/ChoiceMaking.lean#L226) | proved |  |
| The model *M_B*, contingent platonic conditionals, two ideals. | [`ChoiceMaking.choice_neutral_in_modelB`](AxiologicalLogic/ChoiceMaking.lean#L319), [`ChoiceMaking.platonic_contingent`](AxiologicalLogic/ChoiceMaking.lean#L335), [`ChoiceMaking.two_ideals`](AxiologicalLogic/ChoiceMaking.lean#L350) | proved |  |
| Every countable family of at least two designation structures yields a choice making; iterated choices; self-support. | [`product_choiceMaking`](AxiologicalLogic/ChoiceMaking.lean#L474), [`ChoiceMaking.iterated_choices`](AxiologicalLogic/ChoiceMaking.lean#L365), [`ChoiceMaking.iterated_nontrivial`](AxiologicalLogic/ChoiceMaking.lean#L380), [`ChoiceMaking.self_support`](AxiologicalLogic/ChoiceMaking.lean#L359) | proved |  |
| Platonic conditionals under best realization; the good choice is the one whose ideal is the ideal of the model; existence. | [`platonic_iff_best`](AxiologicalLogic/ChoiceMaking.lean#L548), [`best_one_choice`](AxiologicalLogic/ChoiceMaking.lean#L575), [`best_choiceMaking_exists`](AxiologicalLogic/ChoiceMaking.lean#L588) | proved | For finite *W*, as in Proposition 2.15. |
| The two limits; ⊢ δ(*c* → φ) ↔ (δ(*c*) → δ(φ)). | [`ChoiceMaking.limit_first`](AxiologicalLogic/ChoiceMaking.lean#L396), [`ChoiceMaking.limit_second`](AxiologicalLogic/ChoiceMaking.lean#L404), [`thm_good_imp`](AxiologicalLogic/ChoiceMaking.lean#L415) | proved |  |

### 5.5.8 Combining evaluators

| Claim | Lean | Status | Remark |
|---|---|---|---|
| Every assessment that satisfies the constraints has the stated form. | [`assessment_form`](AxiologicalLogic/Aggregation.lean#L201) | proved | Uses only (MV). |
| The majority rule for two candidates; infinite sets of evaluators without a dictator; the unanimity rule. | [`majority_rule`](AxiologicalLogic/Aggregation.lean#L123), [`infinite_rule`](AxiologicalLogic/Aggregation.lean#L157), [`unanimity_iff`](AxiologicalLogic/Aggregation.lean#L174), [`unanimity_violates`](AxiologicalLogic/Aggregation.lean#L181), [`unanimity_necessitarian`](AxiologicalLogic/Aggregation.lean#L208) | proved | The infinite case by a non-principal ultrafilter. Arrow's theorem itself is cited in the text and was not formalized. |
| Values on a common scale determine the good choice by best realization. | [`common_scale`](AxiologicalLogic/Aggregation.lean#L218) | proved |  |

### 5.6.1 Undefinability

| Claim | Lean | Status | Remark |
|---|---|---|---|
| The three principles together are inconsistent (the counterpart of the liar). | [`ModalTheory.liar_argument`](AxiologicalLogic/Undefinability.lean#L127), [`Arith.liar_sentence`](AxiologicalLogic/Undefinability.lean#L209), [`Arith.three_principles_inconsistent`](AxiologicalLogic/Undefinability.lean#L244) | proved | See Theorem 5.27 for the assumptions on *T*. |
| The steps in the proof of Theorem 5.27; both principles are needed. | [`ModalTheory.noncontingent`](AxiologicalLogic/Undefinability.lean#L151), [`ModalTheory.good_box_iff`](AxiologicalLogic/Undefinability.lean#L161), [`Arith.necessity_liar_sentence`](AxiologicalLogic/Undefinability.lean#L215), [`Arith.both_principles_needed`](AxiologicalLogic/Undefinability.lean#L333) | proved |  |
| The sentences valid in a model form a consistent theory of the kind described; in no such model does a formula satisfy both principles. | [`Arith.KModel.theory`](AxiologicalLogic/Levels.lean#L182), [`Arith.KModel.consistent`](AxiologicalLogic/Levels.lean#L203), [`Arith.KModel.replaces`](AxiologicalLogic/Levels.lean#L210), [`no_predicate_in_a_model`](AxiologicalLogic/Levels.lean#L223) | proved | The text requires that formulas that hold at the same worlds may replace each other. In Lean the models have one domain for all worlds, and every operator is interpreted by a function on sets of worlds, which ensures this. |
| If AL is extended by arithmetic in this way, no formula of the extended language defines goodness for all its sentences. | [`Arith.ExtendsAL`](AxiologicalLogic/Undefinability.lean#L302), [`Arith.ExtendsAL.replaces`](AxiologicalLogic/Undefinability.lean#L311), [`no_predicate_in_extended_AL`](AxiologicalLogic/Undefinability.lean#L326), [`extendsAL_satisfiable`](AxiologicalLogic/Levels.lean#L383) | proved | The axioms of AL hold here for all formulas of the extended language. Necessitation, K, EXT□, A1 and A4 are enough. |
| No formula of AL is necessarily equivalent to the statement that it, or its necessity, is not good. | [`no_liar_for_operator`](AxiologicalLogic/Levels.lean#L465) | proved |  |

### 5.6.2 Levels

| Claim | Lean | Status | Remark |
|---|---|---|---|
| The predicates *G_n* with one ideal world: the three principles hold at every level. | [`Arith.mem_level`](AxiologicalLogic/Levels.lean#L309), [`Arith.GPred_iff`](AxiologicalLogic/Levels.lean#L343), [`Arith.stratification`](AxiologicalLogic/Levels.lean#L351), [`Arith.stratified_arithmetic`](AxiologicalLogic/Levels.lean#L363) | proved |  |
| The liar sentence for *G_n* contains *G_n*, so *G_n* does not apply to it. | [`Arith.liar_above_its_level`](AxiologicalLogic/Levels.lean#L403) | proved |  |
| None of several tied choices is good; without Distribution the constraints leave ties open. | [`tied_not_good`](AxiologicalLogic/Choice.lean#L618), [`ties_left_open`](AxiologicalLogic/Choice.lean#L629) | proved |  |
| The argument (P1) to (P4), (C1), (C2), (C). | [`proposition_5_18`](AxiologicalLogic/Choice.lean#L484), [`theorem_5_27`](AxiologicalLogic/Undefinability.lean#L260) | proved in part | (P1) is Proposition 5.18 and (P3) is Theorem 5.27. The other premises and the conclusions are philosophical and not formalized. |

### 5.7 The value-determined propositions

| Claim | Lean | Status | Remark |
|---|---|---|---|
| The silence of descriptive premises, semantically; a system that closed the gap would not be sound. | [`descriptive_silence_semantic`](AxiologicalLogic/Incompleteness.lean#L795), [`closing_the_gap_is_unsound`](AxiologicalLogic/Incompleteness.lean#L808) | proved |  |
| The same facts with other values; a necessary proposition is implied by every proposition. | [`same_facts_other_values`](AxiologicalLogic/Incompleteness.lean#L822), [`necessary_implied_by_all`](AxiologicalLogic/Incompleteness.lean#L850) | proved |  |

## Not formalized

- **Definition 5.9 (NV).** (NV1) and (NV2) speak of a genuine order of values, of all possible worlds and of all values. The framework has no formal counterpart for these notions. (NV3) is the hypothesis of Proposition 5.10.
- **The argument of Section 5.6.2** except (P1) and (P3), which are Proposition 5.18 and Theorem 5.27; and the remark on Kripke's theory of truth.
- **Claims about the literature** (Gödel, Tarski, Arrow, Hansson, Schurz, Russell, Scanlon and others). They were not checked against the sources.
- **Remarks on set theory and class size**, on NFU, and the remark that averaging is undefined on merely ordinal scales.
- **The regress of choices** in Section 5.5.5, which the text describes informally.
- **Section 5.5.9 and Chapter 6**, which draw on earlier results and add no formal claim of their own.
- **Motivation, interpretation and examples in ordinary language** throughout.

## Modelling conventions

These choices were made where the text leaves the formal details open. The author of the paper has confirmed them.

1. **Scale.** *V* is an arbitrary type with a linear order, a parameter of every theorem. Results that need two, three or four values have that as a hypothesis.
2. **Models.** The propositions of a model form a type, and a world is a set of propositions, as in Definition 2.1. `Frame` is the part of the definition without values, `Model` the whole.
3. **Truth in a model.** `M ⊨ φ` means that φ holds at every world of *M*. For δ(φ), ε(φ) and η(φ) this is the same as truth at some world (Proposition 2.4).
4. **Defined symbols.** →, ∧, ↔ and ◇ are abbreviations. ⊤ is *p*₀ ∨ ¬*p*₀ and ⊥ is its negation. Statements about “any tautology” are proved for every φ with `M ⊨ □φ` or with `⊢ □φ`.
5. **Conditions on models.** Principles such as Distribution, BPP, LPP and conditions 1 to 3 are conditions on *M*: every instance holds at every world. They are conditions on the propositions that are *expressible* by formulas, that is, on the propositions ⟦φ⟧ of *M*. What is expressible depends on the interpretation of *M*, and under one interpretation at most ℵ₀ propositions are expressible. The conditions leave the values of the other propositions open. This is the author's decision: necessitarian values are a conjecture, and non-standard models are considered as well.
6. **VI** (Definition 2.3) is a condition on families of value assignments indexed by worlds.
7. **“Entailed by the axioms”** (Section 2.2) means true in all intended models over *V*.
8. **Minimum and maximum** (Section 3.4.1): “min(Γ) = *v*” means that *v* is the value of some member of Γ and that no member has a smaller value; similarly for the maximum.
9. **Derivability.** ⊢ is generated from all classical tautologies (formulas that are true under every Boolean valuation of their parts), the S5 schemata K, T, 4 and 5 and the schemata of Section 4.6 by modus ponens and necessitation. A1 is split into trichotomy and exclusivity.
10. **Derivability from premises** is the relation of Section 4.7; Γ may be infinite, and necessitation is not applied to premises.
11. **Relations between propositions** (Section 5.5): *q* follows from *p* iff *q* belongs to every world to which *p* belongs; *q* is necessary iff it belongs to every world.
12. **Partial value assignments** (Section 5.5.3) are functions into *V* with one additional element for “no value”.
13. **Choice models** (Definition 5.15): the candidates enter only through their index set *J*. “At least two candidates” is a hypothesis where a proof needs it.
14. **Choice making** (Definition 5.21): the choice formulas are descriptive formulas over a designation structure whose designated world plays no role.
15. **Aggregation** (Definition 5.23): a rule is the family of the decisive sets of evaluators.
16. **Arithmetic** (Section 5.6.1): the language has 0, successor, + and ×, countably many further predicates, and countably many sentential operators, one of them □; Gödel numbers are computed by an explicit coding. A theory is a set of formulas that contains the axioms of classical predicate logic with identity, Robinson arithmetic and the axioms of S5 for sentences, and is closed under modus ponens, generalization and necessitation of sentences. Instantiation and the law of identity are assumed only for formulas in which the variable is not free in the scope of an operator. S5 for all formulas (`theorem_5_27_formulas`) and closure under the replacement of provably equivalent formulas (`theorem_5_27_replacement`) are separate hypotheses. *G*(*x*) is any formula with one free variable.

## What the verification does not show

- Lean checks that the theorems follow from the definitions. It does not check that the definitions capture the notions of the paper, or that a Lean statement says what the sentence in the text says. The AI system that wrote the code compared the two for every name in Table 1. This comparison is a reading; [`Statements-side-by-side.pdf`](Statements-side-by-side.pdf) lets a reader repeat it.
- It says nothing about the philosophical claims, about the motivation of the principles, or about the literature.
- “Proved” with the remark “(DN)”, “(MV)” and so on is conditional on these principles, as the paper is.
