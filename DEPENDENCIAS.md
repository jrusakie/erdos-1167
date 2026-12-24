# Qué usa cada teorema

El [inventario de raíces](checker/roots.txt) fija 128 nombres. Las cinco primeras son las conclusiones de `Erdos1167.Certificate`. La [lista de cierres](logs/graph/roots.tsv) añade dos filas de diagnóstico para las definiciones de $SC$ y $Q$. Las dos filas no aumentan el número de teoremas ensayados. Los recuentos se refieren al entorno compilado, antes de normalizar las anotaciones de parámetros en Lean4Lean.

| Teorema | Bit | Declaraciones alcanzadas | De ellas, teoremas | Inductivos | Opacos |
| --- | ---: | ---: | ---: | ---: | ---: |
| `independence_of_zfc` | 1 | 22 204 | 14 642 | 554 | 2 |
| `joint_relative_consistency` | 2 | 22 197 | 14 635 | 554 | 2 |
| `positive_relative_consistency` | 4 | 19 646 | 12 749 | 496 | 2 |
| `negative_relative_consistency` | 8 | 11 389 | 6 956 | 400 | 2 |
| `positive_nonrefutability` | 16 | 19 653 | 12 756 | 496 | 2 |

Cada fila alcanza únicamente los tres postulados `propext`, `Classical.choice` y `Quot.sound`. [Hay una ruta concreta a cada uno de los quince destinos](evidence/axiomas.json). Son caminos de dependencia entre declaraciones, no pruebas de necesidad de esos axiomas. Los dos opacos comunes, `Lean.opaqueId` y `String.Internal.append`, tienen cuerpo. El tercer opaco del conjunto de 128 raíces es `Puente.ruleU`, con cuerpo inspeccionado y máscara 0. No se convierte una definición en postulado para que un comprobador la acepte.

## Separación de las dos ramas

Se comparan las dos consistencias relativas, bits 4 y 8. La columna «resto» incluye los resultados lógicos posteriores, teoremas de comparación y controles alcanzados por otras raíces. Sumar los dos cierres sin descontar su intersección contaría dos veces 8 841 declaraciones.

| Origen | Solo positiva | Solo negativa | Comunes | Resto | Total |
| --- | ---: | ---: | ---: | ---: | ---: |
| Proyecto, incluidas las fuentes adaptadas | 853 | 2 425 | 1 037 | 2 892 | 7 207 |
| Jensen | 1 591 | 0 | 0 | 0 | 1 591 |
| YesMetaZFC | 4 557 | 0 | 0 | 0 | 4 557 |
| Mathlib | 2 489 | 116 | 3 305 | 2 852 | 8 762 |
| Lean | 1 240 | 7 | 4 446 | 220 | 5 913 |
| Batteries | 75 | 0 | 53 | 9 | 137 |
| **Total** | **10 805** | **2 548** | **8 841** | **5 973** | **28 167** |

La unión de los cinco cierres tiene 22 205 nodos. Para 5 962 nodos de las otras raíces, `roots_bitmask` es 0. El [mapa de módulos](logs/graph/modules.tsv) cubre los 1 227 módulos con declaraciones alcanzadas y añade módulos construidos que no aportan nodos, hasta 1 412 módulos distintos. Incluye los 387 módulos del proyecto y los 503 de las dos dependencias de teoría de conjuntos. Los restantes son 387 de Mathlib, 127 de Lean y 8 de Batteries. El mapa registra SHA-256 de la fuente y del objeto, más los componentes de servidor y privados cuando existen. Un módulo importado y uno que aporta un término al cierre tienen significados distintos.

### Recorrido matemático

- **Parte común.** La teoría usa `OAI.PartitionConsistency.SetLanguage.ZF`, `SetLanguage.AC`, `Derives` y `Consistent`. La misma fórmula `Erdos1167.FO.Q` se realiza en modelos con dominios no vacíos. La infraestructura de conjuntos internos incluye códigos inyectivos, funciones definibles, comparación cardinal, mínima elección interna y resultados sobre particiones. La significación de estos términos se examina en [ESPECIFICACION](ESPECIFICACION.md).
- **Positiva.** [Positiva](lean/Enlace/Positiva.lean) emplea `positive_consistency`. La prueba construye [el testigo](lean/Enlace/Nucleo.lean) con `InfinitaryCombinatorics.Jensen.Square.constructible` y `YesMetaZFC.SetTheory.InnerModel.js_gch_l` en la ruta constructible. [Caminatas](lean/Certificado/Caminatas.lean) cierra el caso excepcional, y [Particion](lean/Certificado/Particion.lean) verifica la identificación con $Q$. No se alcanza $SC$.
- **Negativa.** [Negativa](lean/Certificado/Negativa.lean) usa completitud para una estructura numerable con $SC$, [la extracción de medidas](lean/Certificado/Extraccion.lean), la preparación y [el testigo conjunto](lean/Certificado/Contraejemplo.lean). La dependencia de `Cohen.three` y `Mag.Levels.triples_magidor` está comprobada. Los dos resultados finales sobre las flechas se llaman `Puente.Reading.reject_pairs` y `Puente.Reading.accept_triples`. No se alcanzan `Puente.Founded`, `Puente.StableOmega` ni `Puente.Enlace.witness`.
- **Cierre.** [Conclusion](lean/Enlace/Conclusion.lean) usa el debilitamiento explícito de la teoría y combina las dos ramas. [Logica](lean/Certificado/Logica.lean) obtiene las contradicciones en las teorías ampliadas. La no refutabilidad positiva usa solo la positiva.
- **Control de circularidad.** [graph.py](checks/graph.py) exige que $SC$ alcance las condiciones de medida global, finura, completitud, concentración, ultrafiltro y normalidad. Rechaza dependencias de $Q$, el contraejemplo, las cinco raíces, la consistencia, la derivabilidad o `FO.CohenSupercompact` en esa definición. Ninguna de las cinco conclusiones depende de `FO.CohenSupercompact`. La exclusión de nombres se complementa con lectura de las fórmulas, equivalencias demostradas y pruebas adversariales. Un grafo por sí solo no detectaría una recodificación semántica engañosa.

## Cómo inspeccionar el grafo

Los archivos completos están en [logs/graph](logs/graph/). [Fresh.lean](lean/Fresh.lean) lee la declaración elaborada, sigue los nombres del tipo y del valor con `allowOpaque := true`, incluidas las proyecciones, y añade enlaces a constructores, familias de inductivos, recursores y sus reglas, cocientes y primitivas de literales. Hay 871 011 referencias antes de deduplicar y 850 724 ternas distintas. Las 269 009 aristas de tipo y las 545 425 de valor no son las únicas. Se registran 1 270 marcas de instancia y 324 de clase. El recorrido incluye las declaraciones que aparecen realmente en los términos, no todas las instancias disponibles en el entorno.

- [nodes.tsv](logs/graph/nodes.tsv) asocia el identificador con nombre, módulo, clase de declaración, indicadores de instancia y clase, número de parámetros de universo y máscara. Una máscara contiene un bit cuando hay un camino desde esa raíz. Incluye caminos de longitud cero.
- [edges.tsv.gz](logs/graph/edges.tsv.gz) contiene, en orden, identificador de origen, función de la referencia e identificador de destino. La dirección es del usuario de una declaración a la declaración usada.
- [paths.json](logs/graph/paths.json) da un camino para cada dependencia exigida. [summary.json](logs/graph/summary.json) desglosa totales y módulos. [El informe de repetición](logs/fresh.log) comprueba además los argumentos superiores y las mutaciones tipadas.
- [alcance.py](evidence/alcance.py) es un lector aparte que no importa los controladores de verificación. Calcula de nuevo las máscaras por búsqueda en anchura y compara los módulos y los recuentos con los ficheros entregados. [Salida canónica](evidence/alcance.log). Comprueba la coherencia de los datos exportados, no la fidelidad del extractor ni la corrección del núcleo.

Desde la raíz del paquete, con Python 3.10 o posterior, se puede contrastar la tabla completa y buscar un camino concreto sin descargar dependencias.

```sh
python3 -B evidence/alcance.py
python3 -B evidence/alcance.py \
  --root Erdos1167.Certificate.negative_relative_consistency \
  --to Puente.Mag.Levels.triples_magidor
```

El programa devuelve 2 si el destino está en el inventario pero es inalcanzable desde la raíz consultada. Por ejemplo, sustituir el destino por `Erdos1167.FO.CohenSupercompact` permite contrastar la exclusión histórica. Para revisar una ejecución local se añade `--graph RUTA_DEL_INFORME/graph`.

