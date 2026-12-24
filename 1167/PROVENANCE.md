# Provenance and division of work

This is a private research revision of [Juan Rusakiewicz Serna, Erdős problem 1167](https://github.com/jrusakie/erdos-1167/tree/092f3818bfd7bc0543532812620abf56ee525f65). The public source, retrieved by its full commit, remains separate. No revision of that repository was published, submitted or sent for review as part of this work. The date of the local work is recorded in UTC in the reports. The source identifier for this certificate is the SHA-256 of [CODE.sha256](CODE.sha256), `4461620d79bfc90090b451cfedb45fe6fd33d13ee790eb2ab6d5784e09d92e19`.

## Contributions

- **Original project.** The author's [public manuscript, authorship statement](https://github.com/jrusakie/erdos-1167/blob/092f3818bfd7bc0543532812620abf56ee525f65/paper/1167.tex#L344-L345) attributes the direction of the work to Juan Rusakiewicz Serna, the discovery of the countermodel, proofs, Lean development and first text to Anthropic Claude Opus 5.6, and critical readings to instances of OpenAI GPT-6.3-Astra and Claude. The original source reports that a set theory specialist had not reviewed it. [Its citation record](evidence/base/CITATION.cff) and [original notice](evidence/base/NOTICE) are preserved. No new endorsement by that author or a human referee is implied.
- **Earlier positive work.** The reductions are indebted to Erdős, Hajnal, Máté and Rado. The singular square argument follows [DotCSV, *Walks and a partition problem at singular cardinals*](https://github.com/dotcsv/ErdosProblems/tree/efbf9a1aee8aa74fde1d88ffca8554f38b807448/problems/1218), which credits DotCSV for initiating the study and OpenAI Codex for its mathematics and text. The two tests used in the triple colouring trace to notes by Svyable as acknowledged in that paper. The historical and recent sources, including version and theorem distinctions, are in [BIBLIOGRAFIA](BIBLIOGRAFIA.md).
- **Earlier forcing work.** The construction takes its ideas from the original #1167 model, Magidor's forcing, Solovay's argument, and the set-theoretic methods attributed in the papers. Related infrastructure was extracted from [the #1176 revision](https://github.com/jrusakie/erdos-1176/tree/aebbeadb3e40f85d37f23c5462c4382b608ce089). Its [provenance section](https://github.com/jrusakie/erdos-1176/blob/aebbeadb3e40f85d37f23c5462c4382b608ce089/1176.tex#L796-L825) credits Claude Opus 5.6 with the initial construction and other mathematical work, and OpenAI Codex (GPT-6 and GPT-6.3-Astra) with revisions, construction, controls and exposition. The borrowed modules retain their file notices. The source notice for that project is archived at [NOTICE-1176](lean/vendor/Puente/NOTICE-1176). Its references to other #1176 files concern that repository.
- **Present work.** At the request of the project owner, one OpenAI Codex session (GPT-6) reconstructed the statement before examining the proposed solution, tried to refute the key steps, read the primary materials, ran the previous checks, developed the two internal consistency arguments, wrote the adapters and the new audit tools, executed the tests, wrote the present report and revised the papers. The proof from a supercompact constructs a specific preparation and interprets the Cohen and Magidor extensions inside the formal argument. Subsequent work replaces that premise by a finite degree, proves the power gap, compares the premises by internal reflection and shows how to retain a higher supercompact in the alternative construction. These are additional results of the private investigation, with no assertion of historical priority. The new positive proof connects a constructible interpretation to an internal proof of the combinatorial reductions. Neither the negative phenomenon nor the positive square argument is claimed as a new discovery of this session. The use of other systems in the earlier projects is a historical attribution. No second agent, external AI review, external machine or human mathematical review was used for this private revision.

## What was carried over

[The 501-row comparison](evidence/procedencia.tsv) matches the executable inputs to the public tree by path and file digest. Of these, 85 are byte-identical to their counterparts, 12 are modified and 404 are added paths. Added paths include transferred material. A count of paths is not a measure of mathematical originality. [The patch for the twelve existing files](evidence/changes-092f3818.patch) details those changes. The retained proof modules of `Erdos1167`, `FirstOrder`, `Transfer`, `OAI` and `ForcingToolkit` can be compared byte by byte. The optional historical random-term experiment is not part of this release or of its claims. The earlier unmodified paper and supplement remain accessible at the cited public revision.

| Material | Origin, selection and changes |
| --- | --- |
| `lean/Erdos1167/Partition.lean` and `checks/upstream` | [Formal Conjectures e67fd72e](https://github.com/google-deepmind/formal-conjectures/tree/e67fd72ee1f47cc0f1056536be90f642ba124d55). Text snapshots and the statement cast as a proposition. The stub of the original conjecture serves only as a control in the separate bridge |
| `lean/vendor/OAI` | 15 files from [openai/math d8a83e95](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/SetTheory/PartitionConsistency), Apache 2.0. Shared by both projects |
| `lean/vendor/ForcingToolkit` | Generalization of the forcing order and universes from [open-coloring-axiom 2e48a94a](https://github.com/fireflySentinel-experiments/open-coloring-axiom/tree/2e48a94a6daaba1b42ff55c7404534fb3d89fa0c) and parts of #1176. See [the detailed notice](lean/vendor/NOTICE) |
| `lean/vendor/Puente` | 28 files or excerpts from #1176. The [mapping](evidence/puente.tsv) gives original paths, inclusive line ranges where restricted, and both digests. The [differences](evidence/changes-1176.patch) include import changes and isolation from the graph-colouring problem. The checked body of `ruleU` is made opaque to avoid excessive unfolding in the strict checker |
| `lean/Certificado` | 276 modules. [The interface inventory](evidence/interfaces.tsv) specifies eight extracted definitions from [formal-papers 6dd67a89](https://github.com/google-deepmind/formal-papers/tree/6dd67a89b48d42cb9023f599d9554b65ef5cd032), Apache 2.0. They supply comparison interfaces, not theorems relied on without proof. The internal order on bit vectors and some finite case splits adapt the original local stepping-up proofs |
| `lean/Enlace` | 17 modules. Translation between object languages, reconciliation of the ZF schemes and choice, extraction of internal GCH and square, well-founded witness and final declarations |
| `lean/Fragmento` | 60 modules. A single support, a finite degree sentence, preparation and transfer at bounded size, reflection, power counts and additional relative consistency statements. The [examples](examples/) are separate consumers. |
| Set-theoretic dependencies | [YesMetaZFC](https://github.com/lanxinge/YesMetaZFC/tree/fdf328e5e071457225cbe981b98f7091b7e341b5) and [the Jensen development](https://github.com/EgoFakeFantasy/InfinitaryCombinatorics/tree/eea0fcdd451ca92872409ec69bb4d41f6d5fe119/Jensen) are obtained separately. [File inventory](checks/external.tsv), [exact port](checks/external.py), [terms and scope](BIBLIOTECAS.md). Source trees and compiled objects from these two dependencies are not redistributed |
| Checker programs | The pinned programs are fetched separately. The original driver and strict patch are credited to the starting project. [The additional patch](checker/inventory.patch) records the reconstructed environment and diagnoses two negative tests without relying on exception text. The export auditor and the new replay protocol are part of the private extension |

The included [license](LICENSE) and [notice](NOTICE) retain the original Apache 2.0 terms and attributions. Separate dependencies keep their own terms. In particular, the [scope notice](https://github.com/EgoFakeFantasy/InfinitaryCombinatorics/blob/eea0fcdd451ca92872409ec69bb4d41f6d5fe119/NOTICE) for the main InfinitaryCombinatorics library does not grant those terms to its separate Jensen directory. The private verification recipe reads the identified public objects and applies the documented local changes. No grant covering third-party papers, binaries or the excluded directories is asserted here.

## Evidence chronology

1. The initial reading and attacks were written before consulting the proposed proof. Their [original digests](evidence/prelectura.sha256) refer to the original local names. The delivered copies are [the reading](evidence/lectura-inicial.md) and [the attacks](evidence/ataques-iniciales.md).
2. The public source [inventory](evidence/base/source.sha256) and [comparison](evidence/base/comparison.log) precede the [base run](evidence/base/summary.log), its [individual logs](evidence/base/replay/), [signatures](evidence/base/signatures.log) and [formal-conjectures bridge](evidence/base/bridge.log). These belong to the previous result. [history.tsv](evidence/history.tsv) gives original and distributed hashes. Personal paths are replaced by symbolic labels in selected reports. A single diagnostic is explicitly excerpted. Explanations of failures during development are in [the regression notes](evidence/regression/README.md).
3. The original five implications were first reproduced on a smaller development, preserved in a private frozen copy before the finite degree work. That earlier run does not certify the revised files. A later attempt with the finite degree stopped at a [report comparison](evidence/regression/agreement.log) that had not been updated to expect the two additional definitions. The correction affects only verification scripts and the test plan. The [acceptance record](logs/acceptance.json) here is for a new clean run of the current code. Its original 504-entry [input manifest](evidence/core/INPUT.sha256) covers the 501 programs in [CODE.sha256](CODE.sha256), that inventory itself, the license and the [notice](evidence/core/NOTICE). The program set is identical to that of this distribution. The reports use symbolic base paths before hashing.
4. The delivery manifest additionally covers the papers, guides, canonical reports and supplementary evidence. A subsequent reproduction from the actual archive has its own report and identifies that manifest. It is necessarily outside the archive that it verifies. A hash records a particular sequence of bytes. It is not a signature, a timestamp authority, a proof of novelty or certification by the authors of any dependency.


## Checking the earlier vendor notice

On 24 December 2026 the fifteen files under [PartitionConsistency](lean/vendor/OAI/SetTheory/PartitionConsistency/) were checked again against [the pinned upstream directory](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/SetTheory/PartitionConsistency). The recursive response for the whole repository was truncated. The two directory trees used here were resolved separately at that commit. Every local Git blob ID matched. The comparison covers the ten selected files in Forcing and all five in Logic. The distributed [license](lean/vendor/LICENSE) also matches [that commit](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE), blob `261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64`.

These are Git object IDs for the paths relative to that directory. To check a file, run `git hash-object` on it without writing the object. The SHA-256 digests of the distributed bytes are in the [program inventory](CODE.sha256).

~~~text
b897f44e11259b45a576b9754e1e3ee0e12aba47 Forcing/AtomicForcing.lean
4a4a5b6f6e06f61a63ba7195b15a0a3e6e89e115 Forcing/EquivariantMixing.lean
1ce30bc98fde51a76fd48b351dff2d0430e947a9 Forcing/ForcingNames.lean
aba0574a1c6d9012c1386785a537a158fb465e22 Forcing/ForcingQuotient.lean
e20897b88c79cd58e59950759952ce1c9bf6fc20 Forcing/ForcingTruth.lean
9b216a5c4f505a05a63d324fdca86c68bda264bb Forcing/NameActions.lean
708ec1eb6b2ab6f929e37e1f4481c0dd9e23bcd4 Forcing/SupportFilter.lean
0e9e22998318e6828bde29e6edb1595bd1dba296 Forcing/SymmetricChoice.lean
8a0586b98ffdfade7112a7edd303021dbde11672 Forcing/SymmetricNames.lean
3c3c543ea6376745a7613eca44b2c5ceb6c8fe36 Forcing/SymmetricSets.lean
123fee183bda9b684cafbbfcb57df123c46f61bf Logic/Completeness.lean
8daf2a1a0f9add79d74d851353d1382fd7f9a104 Logic/CountableModels.lean
2bfe10da2f2f4728c54dd0477064cd08ebb7e972 Logic/GroundModels.lean
875dacb6e199b823ee0890de6f4e2c6eae7eee04 Logic/Proofs.lean
bbabd0c6d5c2cdee46bb123be449eb4f729357ba Logic/SetLanguage.lean
~~~

For the adapted parts of ForcingToolkit the four source files in [open-coloring-axiom](https://github.com/fireflySentinel-experiments/open-coloring-axiom/tree/2e48a94a6daaba1b42ff55c7404534fb3d89fa0c/lean/OCA/Final) were identified by their upstream object IDs. Their [Apache 2.0 license](https://github.com/fireflySentinel-experiments/open-coloring-axiom/blob/2e48a94a6daaba1b42ff55c7404534fb3d89fa0c/LICENSE) has blob ID `8dada3edaf50dbc082c9a125058f25def75e625a`. It differs from the vendor copy only in the use of braces for the placeholders in the instructional appendix, lines 181 and 189. The [inherited notice](lean/vendor/NOTICE) describes the adaptations. No identity of adapted code with these four files is claimed.

~~~text
da1c7cb6496db4147057168afa58bfc73aa0340f lean/OCA/Final/Basics.lean
17be9713cf94545db01ff47242ae63ce95d148c2 lean/OCA/Final/Choice.lean
a24c2b48a28dda7715337b974c2a56f0b6eac3b2 lean/OCA/Final/System.lean
16472441c0b4ca18aa83ea1c6e0abd5347522fda lean/OCA/Final/Toolkit.lean
~~~
