# Lean sources

[Enlace.Conclusion](Enlace/Conclusion.lean) collects the five requested statements. [Fragmento.Final](Fragmento/Final.lean) gives the finite bound, [Fragmento.Reunion](Fragmento/Reunion.lean) treats the power gap and retention of a higher supercompact, and [Fragmento.Control](Fragmento/Control.lean) checks their types separately. [Enlace.ControlFinal](Enlace/ControlFinal.lean) spells out the hypotheses again using the original sets of axioms and the absence of a derivation of absurdity for **each** number of free variables. [Enlace.Todos](Enlace/Todos.lean) aggregates the targets for checking and replay. [Check](Check.lean) and [CheckControls](CheckControls.lean) retain the historical interfaces and audit the new claims. The [full list of signatures](../logs/signatures.log) is generated from [Signatures.lean](Signatures.lean).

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
| One measure | [Limit support](Fragmento/Sentencia.lean) · [Finite degree](Fragmento/Grado.lean) | [Equivalence](Fragmento/Equivalencia.lean) · [Internal measures](Fragmento/Regreso.lean) |
| The bounded preparation | [Hereditary sets](Fragmento/Herencia.lean) · [Test count](Fragmento/Cabida.lean) | [Short master condition](Fragmento/Reflejada.lean) · [Traces](Fragmento/Trazas.lean) |
| Power and cofinality | [Matrix](Fragmento/Hileras.lean) · [Nice names](Fragmento/Bonitos.lean) | [Power](Fragmento/Potencias.lean) · [Profile](Fragmento/Perfil.lean) |
| Separation | [Restriction](Fragmento/Espejo.lean) · [Segments](Fragmento/Axiomas.lean) | [Limit](Fragmento/Separacion.lean) · [Finite](Fragmento/Escalon.lean) |

[Examples for reuse](../examples/README.md) are standalone consumers, separate from the proof roots.

The old `FirstOrder.Final` takes `FO.CohenSupercompact` as a premise. The five conclusions in `Erdos1167.Certificate` use the internal proof instead. [Dependency table](../DEPENDENCIAS.md) · [Claim map](../COBERTURA.tsv) · [Provenance](../PROVENANCE.md).

## Inspectors

The standalone inspectors include [Fresh](Fresh.lean), [AxiomAudit](AxiomAudit.lean), [Dependencies](Dependencies.lean), [Sharp](Sharp.lean) and [Attacks](Attacks.lean). Deliberate negative inputs are isolated from the theorem library. Source trees under [vendor](vendor/) have their own [notice](vendor/NOTICE) and [transfer record](vendor/Puente/NOTICE-1176).

