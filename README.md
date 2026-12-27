# Axiological Logic

This repository contains the paper *Axiological Logic* by Rafał Dzierwa and a formalization of the paper in the proof assistant [Lean 4](https://lean-lang.org) with the library [Mathlib](https://github.com/leanprover-community/mathlib4).

| File | Content |
|---|---|
| [`Axiological-Logic.pdf`](Axiological-Logic.pdf) | the paper, version of 27 December 2026 |
| [`Statements-side-by-side.pdf`](Statements-side-by-side.pdf) | every numbered item of the paper next to its Lean statement |
| [`COVERAGE.md`](COVERAGE.md) | what is proved, under which name and under which hypotheses |
| [`AxiologicalLogic/`](AxiologicalLogic) | the Lean code |
| [`LICENSE`](LICENSE), [`NOTICE`](NOTICE) | the licence of the Lean code; it does not cover the paper |

**Abstract of the paper.** This paper develops a formal framework for value simpliciter: goodness, evil and neutrality apart from obligation. Axiological logic extends modal logic S5 with operators for good, evil and neutral. In its intended models no proposition is neutral, and the good propositions are the truths of a single ideal. Given the monotonicity of value, this structure amounts to two conditions: goods do not conflict, and whatever conflicts with no good is itself good. The logic is strongly complete for these models. Yet even a complete description of the facts does not prove of any contingent descriptive proposition that it is good. Our main thesis is that this gap between facts and values is epistemic and not metaphysical. The thesis rests on the conjecture that one order of values is genuine and necessary. A gap of the same kind returns at every level when we evaluate the choice between valuations; but whatever a choice makes good rests on conditionals that are good whichever choice is made. As with truth, no consistent theory with S5, some arithmetic and the replacement of provably equivalent formulas can define the goodness of all its own sentences if necessity implies goodness and no proposition is good together with its negation.

## What is proved

All 51 theorems, lemmas, propositions and corollaries of the paper have a complete Lean proof. Among them are strong completeness (Theorem 4.12), the Gap Theorem (Theorem 5.2) and the undefinability of goodness (Theorem 5.27). Of the 17 definitions 16 are formalized; the exception, Definition 5.9, is a philosophical conjecture. The mathematical claims in the running text are covered as well, with the exceptions that [`COVERAGE.md`](COVERAGE.md) lists. That file also has the modelling conventions.

No proof has a gap (`sorry`), and every theorem depends at most on the three standard axioms of Lean: `propext`, `Classical.choice` and `Quot.sound`.

Lean checks the proofs. It does not check that a definition captures the notion of the paper, or that a Lean statement says what the sentence in the paper says. Only a reader can judge this. [`Statements-side-by-side.pdf`](Statements-side-by-side.pdf) sets the two next to each other for this purpose.

The code and its documentation were written by Claude, an AI system by Anthropic, at the request of the author. The same system compared the Lean statements with the paper. Appendix A of the paper reports how AI was used in the work on the paper itself.

The formalization led to corrections in the paper. Copies from before 27 December 2026 do not have them: there the statements that are now Proposition 3.6, Lemma 3.15, Theorem 3.16 and Theorem 5.27 lack a hypothesis.

## How to build and check

Lean is installed with [`elan`](https://github.com/leanprover/elan), which reads the version (Lean 4.37.1) from the file `lean-toolchain`. Then:

```
git clone https://github.com/756cs2ck79-max/axiological-logic-lean
cd axiological-logic-lean
lake exe cache get        # downloads the compiled Mathlib
lake build                # compiles the 24 modules and checks every proof
lake env lean Audit.lean  # lists the axioms that are used, and fails if there are others than the three
```

Without the third line, `lake build` compiles the necessary part of Mathlib from its source, which takes much longer. GitHub repeats the last three steps after every change of this repository ([results](https://github.com/756cs2ck79-max/axiological-logic-lean/actions)).

`lake check --paranoid` checks the proofs again without trusting this build. It needs Linux and the program `bubblewrap`. It builds and exports the project in a sandbox and passes all proofs, with everything that they import from Mathlib, to Lean's kernel and to four external checkers that come with Lean: `lean4lean`, `nanoda`, `con-leche` and `con-ron`. On 27 December 2026 all of them accepted every declaration. This took about 20 minutes on a computer with four cores.

## Files

| Module (in `AxiologicalLogic/`) | Content | Sections of the paper |
|---|---|---|
| `Syntax` | formulas, abbreviations, descriptive and evaluative formulas | 2.1, 5.1 |
| `Model` | models, satisfaction, logical relatedness, VI | 2.1–2.3 |
| `Principles` | (DN), (MV), the three principles, Necessity Implies Goodness | 2.3–2.4 |
| `Disjunction` | Distribution, the Ideal World Theorem, intended models, (NC) and (CO) | 2.4.2–2.5 |
| `MetaProperties` | non-neutrality, LPP, maximal value, good dominance, strict implication, BPP | 3 |
| `Intensional` | intensional models, best realization, revision | 2.4.2 |
| `Countermodels` | underdetermination, the majority model, the other examples | 2, 3 |
| `Extension` | the ideal-world extension, the models of Remark 2.19, the infinite model | 2.4.2–2.5 |
| `ProofSystem` | the axiom system, derivations, consequence from premises | 4.1, 4.5–4.7 |
| `Derivations` | the derivations inside AL | 4.1–4.7 |
| `Soundness` | soundness, axiom by axiom; independence results | 4.5–4.6 |
| `Completeness` | designation structures, strong completeness, “actually” | 4.7 |
| `Incompleteness` | the Gap, descriptive premises, strict extension, the Link | 5.1–5.4, 5.5.1, 5.7 |
| `Range` | possible and necessitarian goods, value gaps | 5.5.2–5.5.3 |
| `Choice` | choice models, dependence on a choice, ties | 5.5.4–5.5.6, 5.6.2 |
| `ChoiceMaking` | choice making, platonic conditionals | 5.5.7 |
| `Aggregation` | combining evaluators | 5.5.8 |
| `Arithmetic` | a language with arithmetic, Gödel numbers, theories, the values of closed terms | 5.6.1 |
| `Diagonal` | the diagonal lemma for formulas with operators | 5.6.1 |
| `Undefinability` | the counterpart of the liar, Theorem 5.27, AL extended by arithmetic | 5.6.1 |
| `Replacement` | two counterexamples: why Theorem 5.27 assumes the replacement of provably equivalent formulas | 5.6.1 |
| `Levels` | models with arithmetic, stratified predicates, Proposition 5.28 | 5.6 |
| `SideClaims` | claims that need specially built models | throughout |
| `Expressible` | propositions that are expressible by formulas, and the others | 2.1, 2.5, 3.1 |

`theorem_4_12` is Theorem 4.12 of the paper, `lemma_5_8` is Lemma 5.8, and so on. The comment above each of these theorems also contains the label of the statement in the LaTeX source, such as `[thm:completeness]`; it stays the same if a later version of the paper numbers the statements differently.

## How to read the statements

| Lean | Paper |
|---|---|
| `Fml` | the set of well-formed formulas |
| `Fml.var n`, `𝔤` | the *n*-th propositional variable, the contingent witness |
| `∼φ`, `φ ⋎ ψ`, `□φ`, `δ φ`, `ε φ`, `η φ` | the primitive operations of the object language |
| `φ ➝ ψ`, `φ ⋏ ψ`, `φ ⭤ ψ`, `◇φ`, `⊤'`, `⊥'` | abbreviations in the object language |
| `¬`, `∧`, `∨`, `→`, `↔`, `∀`, `∃` | the metalanguage |
| `M.den φ`, `M.val φ` | ⟦φ⟧ and *A*⟦φ⟧ in *M* |
| `M.Sat w φ` | *M*, *w* ⊨ φ |
| `M ⊨ φ` | φ holds at every world of *M* |
| `M.Good φ`, `M.Evil φ`, `M.Neutral φ` | φ is good, evil, neutral in *M* |
| `M.DN`, `M.MV`, `M.NecImpGood`, `M.Distribution`, `M.NC`, `M.CO`, `M.LPP`, `M.BPP` | the conditions on *M* with these names |
| `M.Expressible p` | the proposition *p* is expressible in *M*: some formula expresses it (Section 2.1) |
| `M.Intended` | *M* is an intended model (Definition 2.18) |
| `⊢ φ` | φ is a theorem of AL |
| `Prov Ax φ` | φ is derivable from the S5 schemata and the formulas in `Ax` by modus ponens and necessitation |
| `axioms {.BP, .NW} ⊆ Ax` | `Ax` contains the instances of BP and NW; the theorem uses no other schema |
| `Derives ALax Γ φ` | Γ ⊢ φ (Section 4.7) |

Theorem 3.10 (all necessary propositions have equal value) shows the pattern:

```lean
theorem theorem_3_10 (h : M.MV) (hφ : M ⊨ □φ) (hψ : M ⊨ □ψ) : M.val φ = M.val ψ :=
  le_antisymm (theorem_3_9 h hψ φ) (theorem_3_9 h hφ ψ)
```

The hypotheses are named `h`, `hφ` and `hψ`: *M* satisfies (MV), and □φ and □ψ hold in *M*. After the colon stands the conclusion. After `:=` stands the proof: Theorem 3.9, applied twice, gives the two inequalities, and `le_antisymm` joins them to an equation.

## Licence

The Lean code is released under the [Apache License 2.0](LICENSE). This covers the files that end in `.lean` and the project files (`lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `.github/`). Whoever passes on work that is based on the code has to include the text of [`NOTICE`](NOTICE), which names the paper and its author.

The licence does not cover the paper (`Axiological-Logic.pdf`) or the documents that quote it (`Statements-side-by-side.pdf`, `COVERAGE.md` and this file). They can be read here, but they are not released for reuse.
