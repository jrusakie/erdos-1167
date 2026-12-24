# Lean sources

[Enlace.Conclusion](Enlace/Conclusion.lean) is the minimal entry point for the five statements. [Enlace.ControlFinal](Enlace/ControlFinal.lean) spells out the hypotheses again using the original sets of axioms and the absence of a derivation of absurdity for **each** number of free variables. [Enlace.Todos](Enlace/Todos.lean) aggregates the targets for checking and replay. [Check](Check.lean) and [CheckControls](CheckControls.lean) retain the historical interfaces and audit the new claims. The [full list of signatures](../logs/signatures.log) is generated from [Signatures.lean](Signatures.lean).

Run the distribution's `bash verify.sh` from its root first. It materializes a local dependency outside this directory. The clean worker builds the Lean modules in `.verify/job-*/sources/lean`. Open the **corresponding staged Lean project** there to inspect the built sources. Running Lake in this directory before preparation would miss the separately sourced input.

## Reading the implications

| Objective | Start here | Next |
| --- | --- | --- |
| The proposition, its sentence and theory | [Partition](Erdos1167/Partition.lean) · [Reading](FirstOrder/Reading.lean) · [Controls](FirstOrder/Controls.lean) | [Interna](Certificado/Interna.lean) · [Logica](Certificado/Logica.lean) |
| The additional sentence | [Sentencia](Certificado/Sentencia.lean) · [Medidas](Certificado/Medidas.lean) | [Soporte](Certificado/Soporte.lean) · [Extraccion](Certificado/Extraccion.lean) |
| Positive model | [Positiva](Enlace/Positiva.lean) · [Nucleo](Enlace/Nucleo.lean) · [BienFundado](Enlace/BienFundado.lean) | [Constructible](Enlace/Constructible.lean) · [Continuo](Enlace/Continuo.lean) · [Clubes](Enlace/Clubes.lean) |
| Positive combinatorics | [Particion](Certificado/Particion.lean) · [Caminatas](Certificado/Caminatas.lean) | [Pares](Certificado/Pares.lean) · [Ternas](Certificado/Ternas.lean) · [Paso](Certificado/Paso.lean) |
| Counterexample | [Negativa](Certificado/Negativa.lean) · [Contraejemplo](Certificado/Contraejemplo.lean) | [ControlMagidor](Certificado/ControlMagidor.lean) · [TernasMag](Certificado/TernasMag.lean) |
| Local names and truth | [Tablas](Certificado/Tablas.lean) · [Valores](Certificado/Valores.lean) · [Grafos](Certificado/Grafos.lean) | [Verdad](Certificado/Verdad.lean) · [Ordinario](Certificado/Ordinario.lean) |
| Preparation and measures | [ControlCohen](Certificado/ControlCohen.lean) · [Preparada](Certificado/Preparada.lean) | [Accion](Certificado/Accion.lean) · [Conserva](Certificado/Conserva.lean) · [Solovay](Certificado/Solovay.lean) |
| Cohen and Magidor | [TresEtapas](Certificado/TresEtapas.lean) · [RealizarPuntos](Certificado/RealizarPuntos.lean) | [Magidor](Certificado/Magidor.lean) · [ParesMag](Certificado/ParesMag.lean) · [UnionMag](Certificado/UnionMag.lean) |

The old `FirstOrder.Final` takes `FO.CohenSupercompact` as a premise. The five conclusions in `Erdos1167.Certificate` use the internal proof instead. [Dependency table](../DEPENDENCIAS.md) · [Roots and axioms](../logs/graph/roots.tsv) · [Provenance](../PROVENANCE.md).

## Inspectors

The standalone inspectors include [Fresh](Fresh.lean), [AxiomAudit](AxiomAudit.lean), [Dependencies](Dependencies.lean), [Sharp](Sharp.lean) and [Attacks](Attacks.lean). Deliberate negative inputs are isolated from the theorem library. Source trees under [vendor](vendor/) have their own [notice](vendor/NOTICE) and [transfer record](vendor/Puente/NOTICE-1176).

