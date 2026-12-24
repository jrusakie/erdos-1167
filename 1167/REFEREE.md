# Referee's guide

The main claim is Theorem 2.1 of [the paper](paper/1167.pdf#page=2). For $T=\mathrm{ZFC}$, consistency of $T+D_{18}$ suffices for consistency of each of $T+Q$ and $T+\neg Q$. The positive half uses only $\mathrm{Con}(T)$. The conclusions are metatheorems in Lean about a specified classical calculus. A separate [supplement](paper/supplement.pdf) gives arguments on paper under their own hypotheses.

## Reproduce first

Check the archive against the adjacent SHA-256 file. In a fresh extraction follow [REPRODUCE.md](REPRODUCE.md) and run `bash verify.sh`. Require a zero exit and a **new** acceptance file. Compare the program digest, root inventory, stage outcomes and graph with the [archived run](logs/acceptance.json). Record any difference before changing tools. The [archived reports inspector](evidence/reports.py) checks historical evidence only.

## Where a counterexample to the argument could enter

1. **Statement.** Reconstruct the question from [the fixed inputs](checks/upstream/). Are arbitrary families and all internal colourings covered? Can the winning set have the size of a colour other than its own? Inspect the [two definitional equalities](bridge/Bridge.lean) and [the semantic reading](lean/Certificado/Interna.lean).
2. **Theory.** Can a formula with parameters escape one of the schemes? Does consistency in the empty context imply consistency with free variables? [Logica](lean/Certificado/Logica.lean) includes a counterexample to the unrestricted implication. Locate exactly what ZF supplies.
3. **Positive model.** Is the ground constructed or assumed? Are the power set and order type in the square argument internal to the same interpretation? See [BienFundado](lean/Enlace/BienFundado.lean), [Clubes](lean/Enlace/Clubes.lean) and [Caminatas](lean/Certificado/Caminatas.lean).
4. **Negative model.** Can a function which is typed only below one condition escape the simultaneous table? At which step could an uncounted family of tests require one more power set? Check [Tablas](lean/Certificado/Tablas.lean), [Cabida](lean/Fragmento/Cabida.lean) and [the successive extensions](lean/Fragmento/Reserva.lean).
5. **Last extension.** Can a new colouring avoid the uniform decisions? Could an inserted Magidor point invalidate a restricted decision? Is the upper base really the final $2^\lambda$? Follow [Adelanto](lean/Certificado/Adelanto.lean), [SeguridadMag](lean/Certificado/SeguridadMag.lean), [Intervalo](lean/Fragmento/Intervalo.lean) and [Perfil](lean/Fragmento/Perfil.lean).
6. **Last inference.** Expand [the original five](lean/Enlace/ControlFinal.lean) or [the finite-degree statements](lean/Fragmento/Control.lean). Does a hidden parameter supply a model, truth or preservation? Does [assemble](lean/Certificado/Logica.lean) use opposite signs in the two contradictions?
7. **Replay.** Compare [the graph](logs/graph/), [coverage](logs/coverage.json) and [altered cases](MUTACIONES.tsv). Check which annotations Lean4Lean erases, which declarations a kernel regenerates and which checks share a code base. The [trust analysis](CONFIANZA.md) describes the remaining dependencies.

## Record the first discrepancy

Keep the original output. A useful private report identifies the archive and program hashes, tool versions, cache mode, first failing command and stage, then the earliest disputed [claim](COBERTURA.tsv) or [paper line](evidence/manuscrito.tsv). For a mathematical objection give the actual and required statements, exact hypotheses still available, the model in which each object lives and either a witness or the missing inference. For a checker issue include an unchanged passing control and the smallest altered input reaching the intended diagnostic. Separate a refusal to compile, an inequivalent definition, a false implication and an unverified claim of priority. Identify which later statements still follow. Keep any prepared report local.
