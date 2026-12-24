# Three ways into the certificate

The [English overview](README.md) states the result. The [Spanish guide](GUIA-1167.md) begins with a complete graph. The [verdict](DICTAMEN.md) separates the formal result, the mathematical reading, the comparison of hypotheses and the published record. The [referee guide](REFEREE.md) is a short list of ways to challenge the conclusions.

Open the [local diagram](MAPA.html) in a browser to compare the two branches with any of the three hypotheses. It is in Spanish, includes links to the Lean sources and runs entirely offline. [The text version](DEPENDENCIAS.md) gives the arithmetic of the overlaps and directions for following individual proof dependencies.

## For a partition theorist

1. Read [pp. 1–3 of the paper](paper/1167.pdf#page=1). Keep the same index on the colour and its target. Check the cardinal increment, the lower bound on **every** target and the two independent quantifiers over colourings against [Partition](lean/Erdos1167/Partition.lean) and [the upstream comparison](bridge/README.md).
2. Try to make the lower sign fail. [ParesMag](lean/Certificado/ParesMag.lean) gives the obstruction on pairs, while [the singular-cardinal argument](paper/1167.pdf#page=20) explains why selection of the nonzero colour is consistent along each edge. Then try to violate the upper sign with a new colouring. Start at [TernasMag](lean/Certificado/TernasMag.lean) and follow [the three levels](paper/1167.pdf#page=21), especially the two orientations and the union of the groups.
3. Check that the **same** model has both signs and the required power. [Perfil](lean/Fragmento/Perfil.lean) and [Intervalo](lean/Fragmento/Intervalo.lean) give that link. Compare the failure of the proposed strengthening after EHMR Corollary 25.7 with [Part I of the supplement](paper/supplement.pdf#page=2) and the [bibliographic comparison](BIBLIOGRAFIA.md).
4. Turn to [the positive reduction](paper/1167.pdf#page=6) and [Part II](paper/supplement.pdf#page=15). Look in [Caminatas](lean/Certificado/Caminatas.lean) for the exceptional case. Which bound on the order type of a club is needed to choose the next point? What goes wrong with cardinality alone? [Attacks](lean/Attacks.lean) isolates two different bounds.

## For a forcing or large-cardinal specialist

1. Start with [§§5–7](paper/1167.pdf#page=8). Keep separate the initial model, the small preliminary extension, the extension by the lower iteration, the Cohen extension and the final Magidor extension. The [four steps](lean/Fragmento/Reserva.lean) are the shortest way to find the required preservation statements.
2. Trace how a **new** function is represented. [Tablas](lean/Certificado/Tablas.lean) and [Valores](lean/Certificado/Valores.lean) work with names below a condition. [Nombres](lean/Certificado/Nombres.lean) is also useful for comparison with the earlier interface. The old assumptions and their replacements are listed in [the review](REVISION.md).
3. Challenge the support bound. Start from [Grado](lean/Fragmento/Grado.lean) and [Equivalencia](lean/Fragmento/Equivalencia.lean), then inspect [Herencia](lean/Fragmento/Herencia.lean), [Trazas](lean/Fragmento/Trazas.lean), [Cabida](lean/Fragmento/Cabida.lean) and [Intervalo](lean/Fragmento/Intervalo.lean). Which individual codes are in the reflecting set? Which family is only bounded in cardinality? At which stage is $2^\kappa$ computed?
4. Audit [the change of cofinality](paper/1167.pdf#page=17) against [Adelanto](lean/Certificado/Adelanto.lean), [CofMag](lean/Certificado/CofMag.lean), [SeguridadMag](lean/Certificado/SeguridadMag.lean) and [TresEtapas](lean/Certificado/TresEtapas.lean). Compare the formal replacements with the classical arguments in [the supplement](paper/supplement.pdf).
5. For comparisons between premises see [§10](paper/1167.pdf#page=25), [Reunion](lean/Fragmento/Reunion.lean), [Separacion](lean/Fragmento/Separacion.lean) and [Escalon](lean/Fragmento/Escalon.lean). Section 10.4 is a separate argument in ordinary mathematics. The Lean statements about separating **sentences** are exact and more limited.

## For a formal verification specialist

1. Reconstruct the specification from [the two fixed source texts](checks/upstream/) before looking at the proposed proofs. The [bridge](bridge/README.md) compares their formal content under Lean 4.36.0. The main project uses Lean 4.34.1. The proof of the upstream conjecture stub cannot be imported through this comparison.
2. Read [Interna](lean/Certificado/Interna.lean), [Logica](lean/Certificado/Logica.lean), [ControlFinal](lean/Enlace/ControlFinal.lean) and [Fragmento/Control](lean/Fragmento/Control.lean). Distinguish an arbitrary possibly ill-founded model in the negative proof from the particular ground obtained by [BienFundado](lean/Enlace/BienFundado.lean) for the positive proof.
3. Follow [REPRODUCE](REPRODUCE.md). Inspect the [root inventory](checker/roots.txt), [elaborated signatures](logs/signatures.log), [dependency matrix](evidence/alcance.tsv) and [trust account](CONFIANZA.md). Deliberately compare a theorem in the audited list whose row is all zeroes with one used in all three negative arguments.
4. Compare the [expected effects](checks/PLAN.tsv), [actual outcomes](MUTACIONES.tsv), [full logs](logs/) and [development failures](evidence/regression/README.md). Check how the drivers distinguish a real type mismatch from a timeout and how the different declaration counts are reconciled.

## File index

| Question | Entry points |
| --- | --- |
| What is the result and where does each claim stand? | [README](README.md), [DICTAMEN](DICTAMEN.md), [COBERTURA](COBERTURA.tsv), [status and resumption](ESTADO.md) |
| What do $S,Q,T,SC,D_n$ and consistency mean? | [ESPECIFICACION](ESPECIFICACION.md), [initial reconstruction](evidence/lectura-inicial.md), [initial challenges](evidence/ataques-iniciales.md), [review](REVISION.md) |
| Where are the Lean declarations? | [Source map](lean/README.md), [Check.lean](lean/Check.lean), [combined module](lean/Enlace/Todos.lean), [five conclusions](lean/Enlace/Conclusion.lean), [finite bound](lean/Fragmento/Final.lean), [examples](examples/README.md) |
| How can I move from paper to proof? | [PDFs and sources](paper/README.md), [map by TeX line](evidence/manuscrito.tsv), [the explanatory guide](GUIA-1167.md) |
| What existed before? | [Bibliography](BIBLIOGRAFIA.md), [source reading register](evidence/lecturas.tsv), [library choices](BIBLIOTECAS.md), [probes](evidence/ensayos/matriz.tsv), [integration](evidence/ensayos/integracion.tsv), [base run](evidence/base/summary.log) |
| Which declarations are shared? | [Dependency analysis](DEPENDENCIAS.md), [graph](logs/graph/), [paths to axioms](evidence/axiomas.json), [graph reader](evidence/alcance.py) |
| What was run? | [Single entry point](verify.sh), [reproduction](REPRODUCE.md), [acceptance](logs/acceptance.json), [stage summary](logs/run.json), [coverage](logs/coverage.json), [drivers](checker/README.md), [checks](checks/README.md) |
| Who did what and under which terms? | [Provenance](PROVENANCE.md), [credits](NOTICE), [license](LICENSE), [citation](CITATION.cff), [file comparison](evidence/procedencia.tsv), [historical hashes](evidence/history.tsv) |
| How is this copy identified? | [Program inputs](CODE.sha256), [all distributed files except this inventory](SHA256SUMS). The archive checksum and the receipt for the subsequent extraction are beside the archive. |
