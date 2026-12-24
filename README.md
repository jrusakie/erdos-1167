# Erdős #1167 · A Lean certificate of relative independence

**If ZFC with a supercompact cardinal is consistent, ZFC proves neither the general negative stepping-up implication in [Erdős #1167](https://www.erdosproblems.com/1167) nor its negation.** These are syntactic statements proved in Lean's metatheory. For the positive consistency implication, consistency of ZFC alone suffices.

[Read the joint theorem](lean/Enlace/Conclusion.lean) · [Inspect the expanded types](lean/Enlace/ControlFinal.lean) · [Check the result](REPRODUCE.md) · [GitHub Actions](https://github.com/jrusakie/erdos-1167/actions?query=branch%3Acertificate-v4)

## What changed since 092f381

The [earlier paper](https://github.com/jrusakie/erdos-1167/blob/092f3818bfd7bc0543532812620abf56ee525f65/paper/1167.pdf) and [its review](https://erdosproblemaday.com/submission/mfzz9w) describe a conditional Lean theorem with an external hypothesis called CS. The remaining paper argument connected CS to a supercompact cardinal. This version replaces that connection with a direct construction over a countable model. It also formalizes the constructible-model route for the positive direction. The final implications no longer require a separate validation of Section 3 or the universe interpretation of Appendix A. The older conditional results remain available for comparison.

Write $T=\mathrm{ZF}+\mathrm{AC}$, $Q=$ `Erdos1167.FO.Q` and $SC=$ `Erdos1167.Certificate.SC`. Here $SC$ is a first-order sentence expressing existence of a supercompact cardinal. In the table, $\mathrm{Con}(U)$ excludes a derivation of falsehood from the lifted theory at **every** finite variable context. The unabridged statements use `OAI.PartitionConsistency.Derives`.

| Theorem in `Erdos1167.Certificate` | Checked implication |
|---|---|
| [positive_relative_consistency](lean/Enlace/Positiva.lean) | $\mathrm{Con}(T)\Rightarrow \mathrm{Con}(T+Q)$ |
| [positive_nonrefutability](lean/Enlace/Positiva.lean) | $\mathrm{Con}(T)\Rightarrow T\nvdash\neg Q$ |
| [negative_relative_consistency](lean/Certificado/Negativa.lean) | $\mathrm{Con}(T+SC)\Rightarrow \mathrm{Con}(T+\neg Q)$ |
| [joint_relative_consistency](lean/Enlace/Conclusion.lean) | $\mathrm{Con}(T+SC)\Rightarrow\mathrm{Con}(T+Q)\land\mathrm{Con}(T+\neg Q)$ |
| [independence_of_zfc](lean/Enlace/Conclusion.lean) | $\mathrm{Con}(T+SC)\Rightarrow (T\nvdash Q)\land(T\nvdash\neg Q)$ |

## What fails in the negative model

At a single singular strong limit $\lambda$ with $2^\omega<\operatorname{cf}(\lambda)$, the constructor obtains

$$
2^\lambda\longrightarrow(\lambda,4,4,\ldots)^3
\qquad\text{and}\qquad
\lambda\not\longrightarrow(\lambda,3,3,\ldots)^2.
$$

There are countably many colours, with colour zero distinguished. The formal witness has $r=2$, $\gamma=\omega$, $\kappa_0=\lambda$ and $\kappa_n=3$ for positive $n$. Thus the hypothesis of the proposed stepping-up inference holds while its conclusion fails. This witness leaves the two-colour and all-infinite-target variants undecided.

## How to audit the proof

1. **Check the meaning.** [Check.lean](lean/Check.lean) starts with the five new conclusions. It also expands the partition statement. [The statement bridge](bridge/Bridge.lean) checks definitional identities against the [pinned Formal Conjectures file](https://github.com/google-deepmind/formal-conjectures/blob/e67fd72ee1f47cc0f1056536be90f642ba124d55/FormalConjectures/ErdosProblems/1167.lean). The upstream unfinished theorem is an isolated negative control. [Interna](lean/Certificado/Interna.lean) interprets the first-order sentences in arbitrary structures. [Sentencia](lean/Certificado/Sentencia.lean) defines $SC$ via normal fine measures and [Soporte](lean/Certificado/Soporte.lean) checks the supercompactness reading in the set universe.
2. **Trace the negative premise.** Read [Negativa](lean/Certificado/Negativa.lean) backwards from `negative_relative_consistency`. Completeness gives a countable model of $T+SC$ that may be externally ill-founded. [ControlCohen](lean/Certificado/ControlCohen.lean) produces the preparation and Cohen generics with the required preservation. [ControlSingular](lean/Certificado/ControlSingular.lean) obtains the smaller singular cardinal in the same extension. [ControlMagidor](lean/Certificado/ControlMagidor.lean) changes cofinality. [Contraejemplo](lean/Certificado/Contraejemplo.lean) combines the two partition assertions. Check that the proof uses neither external well-foundedness of this ground model nor an additional GCH premise.
3. **Trace the positive premise.** [BienFundado](lean/Enlace/BienFundado.lean) proves existence of a well-founded ground model in Lean's ambient theory, independently of any syntactic consistency premise. It passes to the constructible universe. [Nucleo](lean/Enlace/Nucleo.lean) supplies the cardinal arithmetic and square systems. [Positiva](lean/Enlace/Positiva.lean) completes the combinatorial inference. Lean proves `positive_consistency` directly, so the weaker relative implication can ignore its premise. There is no inference from bare consistency to a transitive model.
4. **Inspect the logical boundary.** [Conclusion](lean/Enlace/Conclusion.lean) combines both results. The only postulates in the recorded closures are `propext`, `Classical.choice` and `Quot.sound`. This is a relative independence result in Lean. It neither establishes the consistency of $T+SC$ nor formalizes the whole metaproof in a weak arithmetic theory.

## Reproduce from a fresh checkout

```sh
bash verify.sh
```

Read [prerequisites and resource estimates](REPRODUCE.md) first. Use the full command for acceptance. The verifier stages new project sources, reconstructs the pinned external library, runs the checks, and writes a new session report. Look for an exit status of zero and `ACCEPTED`. A quicker inspection of the original recorded run is possible with `python3 -B evidence/reports.py`. That command only reconciles evidence.

| Recorded macOS check | Where to inspect |
|---|---|
| 128 roots, including the five conclusions | [Types and axioms](logs/check.log), [expanded signatures](logs/signatures.log), [roots](logs/graph/roots.tsv) |
| 28,167 declarations across the full root set, 22,204 for independence | [Fresh replay](logs/fresh.log), [graph](logs/graph/), [coverage](logs/coverage.json) |
| Lean4Lean, original and strict, and nanoda with altered proof controls | [Original](logs/lean4lean-original.log), [strict](logs/lean4lean-strict.log), [nanoda](logs/nanoda.log), [agreement](logs/agreement.log) |
| 890 modules replayed, plus 132 adversarial cases across the verification | [leanchecker](logs/leanchecker.log), [cases](MUTACIONES.tsv), [bridge](logs/bridge.log) |
| First complete local run on these proof inputs | [Acceptance](logs/acceptance.json), [program hashes](CODE.sha256), [evidence normalization](evidence/core/normalization.tsv) |

The [CI workflow](.github/workflows/certificate.yml) runs a separate Linux check. Its fresh reports are attached to the corresponding Actions run. Consult that run for its actual outcome. The archived local evidence is independent of CI status.

Further technical notes in Spanish cover the [specification](ESPECIFICACION.md), [eight attempts to find a flaw](REVISION.md), [dependencies](DEPENDENCIAS.md) and [trusted base](CONFIANZA.md).

## Credit and review status

Juan Rusakiewicz Serna directed the project. Claude Opus 5.6 produced the original countermodel, proofs, Lean development and paper. OpenAI Codex (GPT-6) developed and checked the new consistency proofs. See [provenance and AI disclosure](PROVENANCE.md), [NOTICE](NOTICE) and [LICENSE](LICENSE). No human specialist review of this certificate is claimed. The previous review concerns the earlier revision.
