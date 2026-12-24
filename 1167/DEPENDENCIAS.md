# Qué usa cada teorema

## Dos recorridos y un solo cálculo

En el [mapa sin conexión](MAPA.html) se puede elegir $H=D_{18}, B$ o $SC$ y ver juntas las dos ramas. Las flechas a continuación expresan pasos matemáticos. Para ver cada referencia de un término a otra declaración se usa el grafo.

- **Rama positiva.** $\operatorname{Con}(T)$ → modelo inicial bien fundado → constructible interno con GCH y cuadrado → modelo de $T+Q$ → $\operatorname{Con}(T+Q)$. La primera flecha se apoya en una construcción en la metateoría de Lean que ya da el modelo sin usar el antecedente.
- **Rama negativa.** $\operatorname{Con}(T+H)$ → modelo numerable por completitud → preparación y extensión de Cohen con las medidas necesarias → extensión de Magidor con los dos signos de las flechas → modelo de $T+\neg Q$ → $\operatorname{Con}(T+\neg Q)$. Con $D_{18}$ hay un paso pequeño antes de la preparación. El modelo inicial puede estar mal fundado.
- **Unión.** $\operatorname{Con}(T+H)$ → ambas consistencias por separado → $(T\nvdash Q)\land(T\nvdash\neg Q)$. La restricción de una teoría a una subteoría se utiliza en la rama positiva.

En la revisión 092f3818, el primer paso que faltaba en cada cadena era pasar de consistencia a una interpretación adecuada de las premisas ambientales. Introducir GCH y cuadrado en el universo ambiente, o introducir allí la hipótesis de Cohen, habría cambiado los tipos. Las construcciones internas permiten evitar esos dos saltos. El [análisis histórico](REVISION.md) distingue entre la suficiencia de los tipos antiguos y el argumento en papel.

## Inventario

El [inventario de raíces](checker/roots.txt) fija 245 nombres. Las cinco primeras son las conclusiones de `Erdos1167.Certificate` con las premisas originales. En el conjunto hay catorce implicaciones cerradas cuya forma se controla por separado. La [lista de cierres](logs/graph/roots.tsv) aporta las cifras de cada teorema y cuatro filas adicionales de diagnóstico para las definiciones de $D_n,B,SC,Q$. Se cuenta el entorno compilado antes de reducir las anotaciones en Lean4Lean.

| Teorema, tras el prefijo común | Bit en el grafo | Declaraciones alcanzadas | De ellas, teoremas | Inductivos | Opacos |
| --- | ---: | ---: | ---: | ---: | ---: |
| `independence_of_zfc` | 1 | 22 240 | 14 669 | 554 | 2 |
| `joint_relative_consistency` | 2 | 22 233 | 14 662 | 554 | 2 |
| `positive_relative_consistency` | 4 | 19 646 | 12 749 | 496 | 2 |
| `negative_relative_consistency` | 8 | 11 425 | 6 983 | 400 | 2 |
| `positive_nonrefutability` | 16 | 19 653 | 12 756 | 496 | 2 |
| `Finite.independence` | — | 22 374 | 14 776 | 555 | 2 |
| `Finite.joint` | — | 22 367 | 14 769 | 555 | 2 |
| `Finite.negative` | — | 11 558 | 7 089 | 401 | 2 |
| `Finite.no_gch` | — | 12 486 | 7 603 | 431 | 2 |
| `Finite.retained` | — | 12 595 | 7 681 | 435 | 2 |
| `Finite.not_forced` | — | 12 614 | 7 695 | 436 | 2 |
| `Local.negative` | — | 11 479 | 7 023 | 401 | 2 |
| `Local.joint` | — | 22 287 | 14 702 | 555 | 2 |
| `Local.independence` | — | 22 294 | 14 709 | 555 | 2 |

Cada fila alcanza únicamente los tres postulados `propext`, `Classical.choice` y `Quot.sound`. [Hay una ruta concreta a cada uno en las catorce filas](evidence/axiomas.json). Son caminos de dependencia entre declaraciones. La necesidad matemática de cada axioma sería otra cuestión. Los dos opacos comunes, `Lean.opaqueId` y `String.Internal.append`, tienen cuerpo. El tercer opaco de la unión de los 245 cierres es `Puente.ruleU`, con cuerpo inspeccionado y máscara 0. No se convierte una definición en postulado para que un comprobador la acepte.

La [matriz de dependencias](evidence/alcance.tsv) proporciona una columna por cada una de las catorce conclusiones. Un 1 indica que la declaración de la fila se alcanza desde esa conclusión, directamente o por dependencias transitivas. Un 0 en toda la fila es posible para un control, una equivalencia de fidelidad o una aplicación adicional, aunque sea una raíz comprobada en sí misma. Por ejemplo, `Slice.smaller` se emplea al separar grados. Ninguna de las catorce conclusiones de arriba requiere esa separación.

## Separación de las dos ramas

Se comparan las dos consistencias relativas originales, bits 4 y 8. La columna «resto» incluye resultados lógicos posteriores, variantes con menos hipótesis, comparaciones y controles alcanzados por otras raíces. Sumar los dos cierres sin descontar su intersección contaría dos veces 8 841 declaraciones.

| Origen | Solo positiva | Solo negativa | Comunes | Resto | Total |
| --- | ---: | ---: | ---: | ---: | ---: |
| Proyecto, incluidas las fuentes adaptadas | 853 | 2 461 | 1 037 | 3 713 | 8 064 |
| Jensen | 1 591 | 0 | 0 | 0 | 1 591 |
| YesMetaZFC | 4 557 | 0 | 0 | 0 | 4 557 |
| Mathlib | 2 489 | 116 | 3 305 | 2 866 | 8 776 |
| Lean | 1 240 | 7 | 4 446 | 223 | 5 916 |
| Batteries | 75 | 0 | 53 | 9 | 137 |
| **Total** | **10 805** | **2 584** | **8 841** | **6 811** | **29 041** |

La unión de los cinco cierres originales tiene 22 241 nodos. Para 6 800 nodos de las otras raíces, `roots_bitmask` es 0. El [mapa de módulos](logs/graph/modules.tsv) cubre los 1 297 módulos con declaraciones alcanzadas y añade módulos construidos que no aportan nodos, hasta 1 476 módulos distintos. Incluye los 449 módulos del proyecto y los 503 de las dos dependencias de teoría de conjuntos. Los restantes son 389 de Mathlib, 127 de Lean y 8 de Batteries. El mapa registra SHA-256 de la fuente y del objeto, más los componentes de servidor y privados cuando existen. Un módulo importado y uno que aporta un término al cierre tienen significados distintos.

### Intersecciones y una dependencia que puede sorprender

- `Finite.negative` y la negativa original comparten 11 270 declaraciones. Quedan 288 exclusivas de la primera y 155 exclusivas de la segunda. La prueba finita y la de límite fuerte comparten 11 297, con 261 exclusivas del grado y 182 exclusivas del límite. Las tres requieren las coloraciones. Ninguna de sus tres conclusiones negativas necesita los módulos de Jensen o YesMetaZFC.
- La consistencia de `Finite.no_gch` y `Finite.retained`, así como la no derivabilidad de `Finite.not_forced`, sí alcanzan 806 declaraciones de YesMetaZFC y una de Jensen. La razón se ve al seguir `Finite.retained`, `Puente.Enlace.continuum` e `InfinitaryCombinatorics.Jensen.Square.pairs`. La [convención de pares](lean/Enlace/Constructible.lean) permite interpretar la **sentencia** de GCH. No se utiliza el teorema de cuadrado para obtener estas negaciones.
- La consistencia positiva comparte 8 840 nodos con `Finite.negative`. Uno de los objetivos del cotejo es evitar que el modelo bien fundado de la primera se cuele en la segunda. Las tres negativas carecen de camino hacia `Puente.Founded` y `Puente.StableOmega`.

### Recorrido matemático

- **Parte común.** La teoría usa `OAI.PartitionConsistency.SetLanguage.ZF`, `SetLanguage.AC`, `Derives` y `Consistent`. La misma fórmula `Erdos1167.FO.Q` se realiza en modelos con dominios no vacíos. La infraestructura de conjuntos internos incluye códigos inyectivos, funciones definibles, comparación cardinal, mínima elección interna y resultados sobre particiones. La significación de estos términos se examina en [ESPECIFICACION](ESPECIFICACION.md).
- **Positiva.** [Positiva](lean/Enlace/Positiva.lean) emplea `positive_consistency`. La prueba construye [el testigo](lean/Enlace/Nucleo.lean) con `InfinitaryCombinatorics.Jensen.Square.constructible` y `YesMetaZFC.SetTheory.InnerModel.js_gch_l` en la ruta constructible. [Caminatas](lean/Certificado/Caminatas.lean) cierra el caso excepcional, y [Particion](lean/Certificado/Particion.lean) verifica la identificación con $Q$. No se alcanza $SC$.
- **Negativa.** [Negativa](lean/Certificado/Negativa.lean) usa completitud para una estructura numerable con $SC$, [la extracción de medidas](lean/Certificado/Extraccion.lean), la preparación y [el testigo conjunto](lean/Certificado/Contraejemplo.lean). La dependencia de `Cohen.three` y `Mag.Levels.triples_magidor` está comprobada. Los dos resultados finales sobre las flechas se llaman `Puente.Reading.reject_pairs` y `Puente.Reading.accept_triples`. No se alcanzan `Puente.Founded`, `Puente.StableOmega` ni `Puente.Enlace.witness`.
- **Negativa desde una sola medida.** [Final](lean/Fragmento/Final.lean) usa [la construcción de cuatro etapas](lean/Fragmento/Reserva.lean), la estimación de tests en [Cabida](lean/Fragmento/Cabida.lean) y [Perfil](lean/Fragmento/Perfil.lean). La vía desde el [límite fuerte](lean/Fragmento/Sentencia.lean) utiliza reflexión y aritmética cardinal local. El grafo exige las cláusulas de medida en ambas sentencias. Excluye $SC$, $Q$ y los predicados de consistencia y prueba en sus definiciones. En `Finite.negative` excluye además la hipótesis del límite, su conclusión negativa y la conclusión negativa original. En `Local.negative` excluye el colapso auxiliar y el grado finito.
- **Cierre.** [Conclusion](lean/Enlace/Conclusion.lean) usa el debilitamiento explícito de la teoría y combina las dos ramas. [Logica](lean/Certificado/Logica.lean) obtiene las contradicciones en las teorías ampliadas. La no refutabilidad positiva usa solo la positiva.
- **Control de circularidad.** [graph.py](checks/graph.py) exige que $SC$ alcance las condiciones de medida global, finura, completitud, concentración, ultrafiltro y normalidad. Rechaza dependencias de $Q$, el contraejemplo, las cinco raíces, la consistencia, la derivabilidad o `FO.CohenSupercompact` en esa definición. Ninguna de las catorce conclusiones depende de `FO.CohenSupercompact`. La exclusión de nombres se complementa con lectura de las fórmulas, equivalencias demostradas y pruebas adversariales. Un grafo por sí solo no detectaría una recodificación semántica engañosa.

## Cómo inspeccionar el grafo

Los archivos completos están en [logs/graph](logs/graph/). [Fresh.lean](lean/Fresh.lean) lee la declaración elaborada, sigue los nombres del tipo y del valor con `allowOpaque := true`, incluidas las proyecciones, y añade enlaces a constructores, familias de inductivos, recursores y sus reglas, cocientes y primitivas de literales. Hay 914 208 referencias antes de deduplicar y 893 432 ternas distintas. Las 280 576 aristas de tipo y las 575 519 de valor no son las únicas. Se registran 1 279 marcas de instancia y 324 de clase. El recorrido incluye las declaraciones que aparecen realmente en los términos, no todas las instancias disponibles en el entorno.

- [nodes.tsv](logs/graph/nodes.tsv) asocia el identificador con nombre, módulo, clase de declaración, indicadores de instancia y clase, número de parámetros de universo y máscara. Una máscara contiene un bit cuando hay un camino desde esa raíz. Incluye caminos de longitud cero.
- [edges.tsv.gz](logs/graph/edges.tsv.gz) contiene, en orden, identificador de origen, función de la referencia e identificador de destino. La dirección es del usuario de una declaración a la declaración usada.
- [paths.json](logs/graph/paths.json) da un camino para cada dependencia exigida. [summary.json](logs/graph/summary.json) desglosa los totales y las clases de declaraciones. [El informe de repetición](logs/fresh.log) comprueba además los argumentos superiores y las mutaciones tipadas.
- [alcance.py](evidence/alcance.py) es un lector aparte que no importa los controladores de verificación. Calcula de nuevo las máscaras por búsqueda en anchura y compara los módulos y los recuentos con los ficheros entregados. [Salida canónica](evidence/alcance.log). Comprueba la coherencia de los datos exportados, no la fidelidad del extractor ni la corrección del núcleo.

Desde la raíz del paquete, con Python 3.10 o posterior, se pueden contrastar las máscaras del grafo y buscar un camino concreto sin descargar dependencias.

```sh
python3 -B evidence/alcance.py
python3 -B evidence/alcance.py \
  --root Erdos1167.Certificate.negative_relative_consistency \
  --to Puente.Mag.Levels.triples_magidor
```

El programa devuelve 2 si el destino está en el inventario pero es inalcanzable desde la raíz consultada. Por ejemplo, sustituir el destino por `Erdos1167.FO.CohenSupercompact` permite contrastar la exclusión histórica. Para regenerar la matriz y los caminos se usan `--matrix` y `--paths` con dos rutas de salida aún inexistentes y fuera de la extracción. Para revisar una ejecución local se añade `--graph RUTA_DEL_INFORME/graph`.
