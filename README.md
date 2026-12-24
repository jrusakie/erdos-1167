# Erdős problem 1167 · The general negative stepping-up lemma is independent of ZFC

[Paper (PDF)](paper/1167.pdf) · [Supplement (PDF)](paper/supplement.pdf) · [Lean theorems](lean/Check.lean) · [Lean runs](https://github.com/jrusakie/erdos-1167/actions/workflows/lean.yml) · [Statement runs](https://github.com/jrusakie/erdos-1167/actions/workflows/statement.yml)

**Question.** Let $S$ be the statement that for all finite $r\ge2$, all infinite cardinals $\lambda$, all ordinals $\gamma\ge2$ and all cardinals $\kappa_\alpha\gt r$ $(\alpha\lt\gamma)$

$$2^\lambda\to(\kappa_\alpha+1)^{r+1}_{\alpha\lt\gamma}\quad\text{implies}\quad\lambda\to(\kappa_\alpha)^{r}_{\alpha\lt\gamma}.$$

Problem 1167 of Erdős, Hajnal and Rado asks whether $S$ is true. This is `erdos_1167` in [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/e67fd72ee1f47cc0f1056536be90f642ba124d55/FormalConjectures/ErdosProblems/1167.lean).

**Result.** If ZFC with a supercompact cardinal is consistent, then ZFC proves neither $S$ nor its negation.

- **The statement $S$ can fail.** There is a generic extension with a singular cardinal $\lambda$ of uncountable cofinality such that $2^\lambda\to(\lambda,4,4,4,\dots)^3$ but $\lambda\not\to(\lambda,3,3,3,\dots)^2$. So $S$ fails there for $r=2$ and countably many colours.
- **The statement $S$ can hold.** It follows from GCH and Jensen's square principle at singular cardinals, in particular from $V=L$.

The first part is new, as far as we know. The second part is essentially known; only its formal proof is new. See [the paper](paper/1167.pdf), Section 6.

## What is proved where

| Statement | Justification |
|---|---|
| The Lean proposition is that of Formal Conjectures | [`bridge/`](bridge/): proof by `rfl` for a copy of the two definitions, compiled against Formal Conjectures itself |
| $S$ is expressed by a sentence $Q$ in the language of $\in$ and $=$ | Lean, `FO.faithful`, no hypothesis |
| Every condition of a certain Cohen forcing forces a formula $\Phi_V$ | Lean, `forced_PhiV`, for every strongly inaccessible $\lambda$ |
| If $\Phi_V$ is true for $\lambda$, and $\lambda$ is sufficiently supercompact, then a countable model of ZFC violates $Q$, and ZFC does not derive $Q$ | Lean, `FO.exists_model`, `FO.not_provable` |
| The hypothesis of the last theorem is true in a generic extension of a model with a supercompact cardinal | Paper, Section 3 (about three pages), from the forcing theorem and Laver's theorem |
| If GCH holds, and $\square_\kappa$ for all singular $\kappa$, then ZFC does not derive the negation of $Q$ | Lean, `Textbook.not_refutable_of_jensen` |
| GCH and $\square_\kappa$ hold in $L$ | Theorems of Gödel and Jensen |
| The theorems of Lean above are true in every transitive model of ZFC with inaccessible cardinals $\theta_0\lt\theta_1\lt\cdots$, if `Type n` is read as the set of all sets of rank less than $\theta_n$ | Paper, Appendix A |

So the independence theorem as a whole is **not** a single theorem of Lean. Lean proves that a ZFC proof of $S$ would refute an explicit hypothesis, `FO.CohenSupercompact`. That this hypothesis can be satisfied is proved on paper. ZFC does not prove it, if ZFC is consistent, because it implies that there is a measurable cardinal.

## What to check first

1. **The statement.** [`Partition.lean`](lean/Erdos1167/Partition.lean) contains the definition of the partition relation and the proposition `Statement`. [`checks/compare.py`](checks/compare.py) compares the text with Formal Conjectures, and [`bridge/`](bridge/) compares the propositions in Lean. Both are also run on altered copies, and must report them.
2. **The sentence $Q$ and the axioms of ZFC.** [`Sentence.lean`](lean/FirstOrder/Sentence.lean) and [`SetLanguage.lean`](lean/vendor/OAI/SetTheory/PartitionConsistency/Logic/SetLanguage.lean). In [`Controls.lean`](lean/FirstOrder/Controls.lean) the theorems `realize_Q` and `realize_extensionality`, …, `realize_AC` say in ordinary notation what they mean in an arbitrary structure.
3. **The theorems.** [`Check.lean`](lean/Check.lean) restates the four theorems that the paper uses, with all hypotheses written out, and prints the axioms. The formula $\Phi_V$ is `phiV` in [`Cohen.lean`](lean/Transfer/Cohen.lean); the forcing relation for simple formulas is in [`Forcing.lean`](lean/Transfer/Forcing.lean).
4. **The part on paper.** Sections 3 and 4 of [the paper](paper/1167.pdf): Lemma 3.1, Proposition 3.2, Lemma 3.4, the five steps of the proof, and the short argument for $L$. It quotes the forcing theorem, Laver's theorem and the characterisation of supercompact cardinals by embeddings and by ultrafilters, and for $L$ the theorems of Gödel and Jensen. The dictionary at the end of Appendix A says what the theorems of Lean mean in a model of set theory.

A reader who prefers a proof without Lean finds one for each half in [the supplement](paper/supplement.pdf).

## Reproduce the checks

Needed: [elan](https://lean-lang.org/install/), Git, Bash and Python 3. Lean and Mathlib are pinned to 4.34.1.

```sh
cd lean && lake exe cache get && cd ..
bash verify.sh
```

This compares the statement with the pinned text of Formal Conjectures, searches the sources for `sorry`, `axiom`, `native_decide` and similar commands, builds the project, checks the theorems and their axioms (`propext`, `Classical.choice`, `Quot.sound`, for every declaration of the project), and replays all modules with `leanchecker`. The [workflow Lean](.github/workflows/lean.yml) does this on fresh machines, together with the two checkers named below; the [workflow Statement](.github/workflows/statement.yml) builds the bridge.

`bash verify.sh --checkers` also checks the theorems, with everything on which they depend, by two other implementations of the kernel: [Lean4Lean](https://github.com/digama0/lean4lean) and [nanoda](https://github.com/ammkrn/nanoda_lib) (this needs `cargo`). See [`checker/`](checker/) for details and [`logs/`](logs/) for the output of our runs. [`lean/README.md`](lean/README.md) lists the definitions that a person has to read, and all modules.

These checks cannot show that the definitions are the intended ones, that the part on paper is correct, or that the result is new.

## Proof map

| Step | Lean |
|---|---|
| Cohen subsets of $\lambda$: generic systems, captured functions | [`Frames`](lean/Erdos1167/Frames.lean), [`Ground`](lean/Erdos1167/Ground.lean), [`Transfer/Cohen`](lean/Transfer/Cohen.lean) |
| Typical points, from $\lambda$-complete ultrafilters | [`Supercompact`](lean/Erdos1167/Supercompact.lean), [`Typical`](lean/Erdos1167/Typical.lean) |
| A cardinal $\mu\lt\lambda$ with $\mathrm{cf}(\mu)=\omega$, $2^\omega\lt\mu$ and $2^\mu=\mu^+$ | [`Solovay`](lean/Erdos1167/Solovay.lean) |
| Magidor's forcing, and the decision of names by lower parts of conditions | [`Magidor`](lean/Erdos1167/Magidor.lean), [`MagidorIndex`](lean/Erdos1167/MagidorIndex.lean), [`MagidorPure`](lean/Erdos1167/MagidorPure.lean), [`MagidorInstance`](lean/Erdos1167/MagidorInstance.lean) |
| The positive relation for triples | [`Names`](lean/Erdos1167/Names.lean), [`Levels`](lean/Erdos1167/Levels.lean), [`Clusters`](lean/Erdos1167/Clusters.lean), [`Positive`](lean/Erdos1167/Positive.lean) |
| The negative relation for pairs | [`Pairs`](lean/Erdos1167/Pairs.lean), and `frc_negF` in [`Transfer/Magidor`](lean/Transfer/Magidor.lean) |
| From forced formulas to a countable model of ZFC | [`Transfer/Magidor`](lean/Transfer/Magidor.lean), [`FirstOrder/NotQ`](lean/FirstOrder/NotQ.lean), [`FirstOrder/Final`](lean/FirstOrder/Final.lean) |
| The positive side | [`Cases`](lean/Erdos1167/Cases.lean), [`SquareCase`](lean/Erdos1167/SquareCase.lean), [`MainB`](lean/Erdos1167/MainB.lean) |
| Controls: known cases, the two side conditions, the forcing language, the calculus | [`KnownCases`](lean/Transfer/KnownCases.lean), [`Literal`](lean/Transfer/Literal.lean), [`Sanity`](lean/Transfer/Sanity.lean), [`Controls`](lean/FirstOrder/Controls.lean) |

## What is not claimed

- The result is a relative consistency result. We do not know whether a large cardinal is necessary for the failure of $S$.
- The special cases with two colours, or with infinite targets only, are not decided; nor is the case $r=3$ with finitely many colours and exactly one infinite target, which is singular.
- Problem 1218 is a question under GCH. GCH fails in the extension that violates $S$, so that problem is not affected.
- The search for earlier results covered arXiv, Zenodo, GitHub and the papers that cite the book of Erdős, Hajnal, Máté and Rado, on 23 and 24 December 2026. MathSciNet and zbMATH were not available.

## Authorship and sources

Juan Rusakiewicz Serna, December 2026. The work was done with AI systems, at the request and under the direction of the author. Claude Opus 5.6 (Anthropic) found the model, wrote the proofs and the Lean development, and drafted the text. Instances of GPT-6.3-Astra (OpenAI) and of Claude were used as critical readers. No specialist in set theory has checked the work so far; corrections are welcome as [issues](https://github.com/jrusakie/erdos-1167/issues).

[`NOTICE`](NOTICE) lists the code that comes from other projects. The bibliography is in the paper. To cite this work use [`CITATION.cff`](CITATION.cff) and give the revision. Licence: [Apache 2.0](LICENSE).
