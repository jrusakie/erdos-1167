# Estado reproducible de la revisión privada

**Corte del expediente** · 2026-12-24 17:39:21 UTC. La [aceptación](logs/acceptance.json) corresponde al contenido de los programas del paquete. Se identifica el informe mediante `f68bf003b965fa3570dff9e25b719592`. La revisión de programas está fijada por el SHA-256 de [CODE.sha256](CODE.sha256).

~~~text
4461620d79bfc90090b451cfedb45fe6fd33d13ee790eb2ab6d5784e09d92e19
~~~

El [inventario de la entrada](evidence/core/INPUT.sha256) del primer control de esta versión enumera los 501 programas, su inventario, el aviso y la licencia. Las 245 raíces y los 29 pasos se conservan en [logs](logs/). Se exige el mismo conjunto de programas al verificar la distribución con el [inventario de la entrega](SHA256SUMS), que cubre también los documentos y los informes. Este archivo es una síntesis técnica de reanudación. Excluye el diario privado de trabajo.

## Qué está resuelto

[Cinco implicaciones con las premisas originales](lean/Enlace/ControlFinal.lean), [grado finito y otras implicaciones](lean/Fragmento/Control.lean), [revisión adversarial](REVISION.md), [matriz de declaraciones](COBERTURA.tsv), [alteraciones](MUTACIONES.tsv), [manuscritos](paper/README.md) y [análisis de confianza](CONFIANZA.md). El [dictamen](DICTAMEN.md) identifica la última inferencia. Las cuestiones que requieren su propio argumento están registradas como P1–P4 y U1–U7. No se requieren para la conclusión de independencia relativa verificada.

## Puntos de recuperación

Fechas del 24 de diciembre de 2026, en UTC. Se omiten objetos provisionales, ubicaciones locales e instrucciones que solo funcionarían en la máquina del trabajo.

| Hito | Resultado y decisión |
| --- | --- |
| Reconstrucción inicial | Se fijaron los cuantificadores y un caso límite antes de leer la solución. Se conservaron [la lectura](evidence/lectura-inicial.md), [los ataques](evidence/ataques-iniciales.md) y [sus huellas](evidence/prelectura.sha256). |
| 05:07 y 05:26 | El primer ensamblaje lógico era condicional. La [reproducción de 092f3818](evidence/base/summary.log) permitió identificar los supuestos ambientales que quedaban por realizar. |
| 08:37–10:41 | Se obtuvo una medida en la extensión de Cohen y se construyó una extensión de Magidor común para las dos flechas. Se conectaron las cinco firmas. Todavía era una elaboración incremental. |
| 10:53–11:40 | La repetición detectó una importación antigua. El control de inductivos y la primera ejecución estricta obligaron a revisar las presentaciones de definiciones. Se descartó toda evidencia de aceptación incremental. [Fallos y correcciones](evidence/regression/README.md). |
| 12:47 | Aceptación y conservación de una primera versión con las cinco firmas y 128 raíces. Se separó de la investigación sobre el grado. Sus informes no se usan como aceptación de esta entrega. |
| 13:09–14:58 | Se redujo la entrada a un soporte límite fuerte y luego a un grado finito. Se probaron las separaciones y el mantenimiento de un supercompacto superior. El recuento de las trazas y de los ensayos culminó en $D_{18}$. |
| 15:04–16:27 | Al auditar los grados se diferenciaron dos agotamientos de recursos de los rechazos efectivos. La comparación del grafo de una primera versión con 245 raíces se detuvo porque esperaba dos filas de diagnóstico en vez de cuatro. Se fijó el conjunto exacto y se añadieron controles de omisión, duplicación y sustitución. |
| 2026-12-24 16:27:36 a 2026-12-24 17:39:21 | Con la nueva entrada se ejecutó el [control limpio](evidence/core/runner.log) completo. Se reconstruyeron desde fuentes las bibliotecas específicas y el desarrollo, con cachés de dependencias fijadas. No se aceptó como sustituto el intento anterior. |
| Expediente | Cotejo de firmas, grafo, [artículo y suplemento recompuestos](evidence/edicion.json), [referencias de Lean por línea del manuscrito](evidence/manuscrito.tsv), controles y [procedencia](PROVENANCE.md). Las dos ediciones de cada PDF coincidieron byte por byte al recomponerlo con los parámetros indicados. |

## Último comando y comprobación siguiente

Con las dependencias descritas en [REPRODUCE.md](REPRODUCE.md), el comando de aceptación es

~~~sh
bash verify.sh --accept
~~~

El proceso del núcleo terminó con código 0 y sin verificadores pendientes. La línea de salida fue

~~~text
ACCEPTED f68bf003b965fa3570dff9e25b719592 245 roots, including the five required claims
~~~

Para inspeccionar la copia canónica sin compilar ni usar la red se pueden ejecutar

~~~sh
python3 -B evidence/reports.py
python3 -B evidence/alcance.py
~~~

El control que debe seguir al empaquetado es comprobar el hash exterior, extraer en un directorio nuevo, cotejar las sumas y ejecutar de nuevo la aceptación completa. El resultado de ese control debe buscarse en el recibo exterior `REPRODUCCION.md`. No puede formar parte del archivo cuyo hash y reproducción certifica. Si falta el recibo, esta copia documenta solo la ejecución sobre el núcleo. Si se reanuda el trabajo sobre otra versión, consérvese la primera diferencia, su entrada y el registro que la explica antes de introducir cambios.

La primera cuestión matemática abierta para un refuerzo sería una construcción del contraejemplo con una entrada más débil. El paso delimitado es la obtención de las medidas para la extensión de Cohen y la singularización. Es una ampliación posible. No hay un uso pendiente de un argumento en papel para deducir las cinco firmas en Lean.
