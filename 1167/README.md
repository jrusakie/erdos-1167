# Erdős problem 1167 · A finite supercompactness bound

**Conditional independence in a specified calculus for ZFC.** In Lean's metatheory, consistency of ZFC with the finite degree $D_{18}$ below implies that ZFC proves neither the membership sentence $Q$ for the problem nor its negation. Consistency of ZFC alone suffices for consistency with $Q$. The file [Fragmento/Final.lean](lean/Fragmento/Final.lean) contains the three finite-degree implications. The five implications with the original premises are collected in [Enlace/Conclusion.lean](lean/Enlace/Conclusion.lean).

[Read by subject](START-HERE.md) · [Proof map](MAPA.html) · [Main paper](paper/1167.pdf) · [Classical supplement](paper/supplement.pdf) · [Guía en castellano](GUIA-1167.md) · [Reproduce](REPRODUCE.md) · [Try to refute](REFEREE.md)

## The exact question

For every natural number $r\ge 2$, infinite cardinal $\lambda$, ordinal $\gamma\ge 2$ and family of cardinals $(\kappa_i)_{i<\gamma}$ with $r<\kappa_i$ for **every** $i$, is the following implication true?

$$
2^\lambda\longrightarrow(\kappa_i+1)_{i<\gamma}^{r+1}
\quad\Longrightarrow\quad
\lambda\longrightarrow(\kappa_i)_{i<\gamma}^{r}.
$$

In $\nu\longrightarrow(a_i)_{i<\gamma}^s$, for every set $A$ of cardinality $\nu$ and every colouring of its $s$-element subsets, some $i<\gamma$ and $H\subseteq A$ satisfy $|H|=a_i$ and every $s$-element subset of $H$ has colour **that same** $i$. The increment of a target is cardinal addition. Each arrow quantifies over its own sets and colourings, in the same type universe as the cardinals. See the [pinned question](https://github.com/google-deepmind/formal-conjectures/blob/e67fd72ee1f47cc0f1056536be90f642ba124d55/FormalConjectures/ErdosProblems/1167.lean), [partition relation and proposition](lean/Erdos1167/Partition.lean), [definitional comparisons](bridge/README.md) and [membership reading](ESPECIFICACION.md).

## Hypotheses and declarations

Write $T=\mathrm{ZF}\cup\{\mathrm{AC}\}$ in the calculus used here. $T+\varphi$ adds the single closed formula $\varphi$. Consistency means that there is no derivation of absurdity in **any** finite variable context after weakening the theory. For theories extending ZF this is equivalent to the corresponding assertion about context zero. See [Logica](lean/Certificado/Logica.lean).

Set $\theta_0(\kappa)=\kappa$ and $\theta_{i+1}(\kappa)=2^{\theta_i(\kappa)}$. For a fixed ordinary natural number $n$, $D_n$ asserts the existence of an uncountable $\kappa$ with a normal fine $\kappa$-complete ultrafilter on $\mathcal P_\kappa(X)=\{a\subseteq X:|a|<\kappa\}$ for one set $X$ of cardinality $\theta_n(\kappa)$. The alternative $B$ uses one support of strong limit size strictly above $\kappa$. The original $SC$ quantifies over **all** sets $X$ for the same $\kappa$. All three are first-order sentences. Their internal and ambient readings are compared in [the specification](ESPECIFICACION.md) and in [Control](lean/Fragmento/Control.lean). No ambient large cardinal or forcing preservation is a parameter of the consistency theorems.

Every row below is proved in Lean. Names are relative to `Erdos1167.Certificate`.

| Assumption | Conclusion | Theorem |
| --- | --- | --- |
| $\mathrm{Con}(T)$ | $\mathrm{Con}(T+Q)$ | [positive_relative_consistency](lean/Enlace/Positiva.lean) |
| $\mathrm{Con}(T)$ | $T\nvdash\neg Q$ | [positive_nonrefutability](lean/Enlace/Positiva.lean) |
| $\mathrm{Con}(T+SC)$ | $\mathrm{Con}(T+\neg Q)$ | [negative_relative_consistency](lean/Certificado/Negativa.lean) |
| $\mathrm{Con}(T+SC)$ | $\mathrm{Con}(T+Q)\land\mathrm{Con}(T+\neg Q)$ | [joint_relative_consistency](lean/Enlace/Conclusion.lean) |
| $\mathrm{Con}(T+SC)$ | $T\nvdash Q$ and $T\nvdash\neg Q$ | [independence_of_zfc](lean/Enlace/Conclusion.lean) |
| $\mathrm{Con}(T+D_{18})$ | The same three conclusions as in the previous three rows | [Finite.negative, Finite.joint, Finite.independence](lean/Fragmento/Final.lean) |
| $\mathrm{Con}(T+B)$ | The same three conclusions | [Local.negative, Local.joint, Local.independence](lean/Fragmento/Conclusion.lean) |

The two consistencies concern **separate** extensions. In the positive proof the Lean metatheory already supplies a well-founded ground model by a theorem. The proof of `positive_consistency` can therefore ignore the consistency premise of its relative version. It does not infer a transitive model from bare syntactic consistency. The negative proofs start from countable models given by completeness, with no external well-foundedness or standardness assumption.

## One negative model

In one model, a singular strong limit $\lambda$ satisfies

$$
\lambda\nrightarrow(\lambda,(3)_\omega)^2
\qquad\text{and}\qquad
2^\lambda\longrightarrow(\lambda,(4)_\omega)^3 .
$$

Zero has target $\lambda$. Each positive integer has target three for pairs and four for triples. The first sign is a colouring avoiding both alternatives. The second sign holds for **every** colouring on the actual power set size in that model. Thus $r=2,\gamma=\omega$ and all targets meet the lower bound. One such instance refutes the universal assertion in that model.

For every fixed $d\ge17$, consistency with $D_{d+1}$ suffices for a [model](lean/Fragmento/Perfil.lean) with these signs and singular strong limits $2^{\aleph_0}<\mu<\lambda$ satisfying $\operatorname{cf}\mu=\omega$, $2^\mu=\mu^+$, $\operatorname{cf}\lambda=\mu^+$ and $\lambda^{+d}\le 2^\lambda$. Here $\lambda^{+d}$ means $d$ successive cardinal successors. In particular the model fails GCH. A model may depend on $d$.

[Reunion](lean/Fragmento/Reunion.lean) proves in addition
$$
\mathrm{Con}(T+SC)\ \Longrightarrow\
\mathrm{Con}(T+SC+\neg Q+\neg\mathrm{GCH}).
$$
The retained supercompact lies above the singular witness. Under its own consistency, $T+SC$ cannot prove $Q$. This is a one-sided conclusion about the stronger theory.

## What has changed and where to check it

[Revision 092f3818](https://github.com/jrusakie/erdos-1167/tree/092f3818bfd7bc0543532812620abf56ee525f65) already proposed the model, the combination of the two arguments and substantial formal combinatorics. Its conditional interfaces and paper reductions can be compared with the [original run](evidence/base/summary.log) and [review](REVISION.md). This private revision constructs and connects the needed interpretations, the bounded preparation, the Cohen and Magidor extensions, the positive constructible model and the final syntactic inferences. It also gives the finite-degree bound, simultaneous power estimate and [separation](lean/Fragmento/Separacion.lean) of hypotheses, including [degrees at distance at least three](lean/Fragmento/Escalon.lean).

From an unmodified distribution with the [prerequisites](REPRODUCE.md) run

~~~sh
bash verify.sh
~~~

Compare [the printed signatures](logs/signatures.log), [245 roots](checker/roots.txt), [archived acceptance](logs/acceptance.json), [checker coverage](logs/coverage.json), [claim table](COBERTURA.tsv) and [mutation results](MUTACIONES.tsv). The 14 closed implications reach only `propext`, `Classical.choice` and `Quot.sound` as Lean axioms. The [dependency analysis](DEPENDENCIAS.md) and [trust account](CONFIANZA.md) detail the common inputs of the verifiers and their limits.

## Boundaries and credit

This proves implications between assertions of syntactic consistency and non-derivability in Lean's metatheory. There is no proof here of the strong premise, its necessity or optimality, a negative model from $\mathrm{Con}(T)$ alone, or a primitive recursive proof reduction certified in weak arithmetic. Section 10.4 of the paper gives a separate comparison in ordinary mathematics. The construction leaves open the outstanding two-colour and all-infinite-target subcases, as well as the GCH question in [problem 1218](https://www.erdosproblems.com/1218). A square-bracket partition relation asks a different question.

The original work was requested and directed by Juan Rusakiewicz Serna. It credits Claude Opus 5.6 (Anthropic) with the model, proofs, Lean and draft, and identifies subsequent AI readings. OpenAI Codex (GPT-6) carried out this private revision in a single session. See [PROVENANCE](PROVENANCE.md), [NOTICE](NOTICE), [LICENSE](LICENSE), [CITATION.cff](CITATION.cff) and [the literature comparison](BIBLIOGRAFIA.md). No priority, human review, editorial decision, endorsement or publication of this revision is claimed.
