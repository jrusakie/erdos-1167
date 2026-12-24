# Erdős #1167 · Reproducción del archivo privado

**Dos comprobaciones completas terminaron con código 0 en el mismo Mac.** La primera fijó las pruebas y generó los informes del paquete. La segunda empezó desde una extracción del archivo final. Coinciden los 245 teoremas raíz, sus tipos impresos, el grafo de términos, el inventario de los comprobadores y el contenido de la exportación a nanoda. Los resultados son implicaciones de consistencia relativa demostradas en la metateoría de Lean.

[Dictamen](1167/DICTAMEN.md) · [Guía de lectura](1167/START-HERE.md) · [Mapa](1167/MAPA.html) · [Relectura crítica de la extracción](reproduccion/LECTURA-FINAL.md) · [Comparación completa](reproduccion/cotejo.json)

## Identidad de la entrega

- [Archivo privado](1167-private-4461620d79bf.tar.gz) de 5 629 552 bytes. [Suma separada](1167-private-4461620d79bf.tar.gz.sha256) `a19774c27aca14ccf135c909490db197da053e7c8b09a6667d11622cc50137d3`.
- [Inventario de entrega](1167/SHA256SUMS) de 706 entradas y un archivo adicional, el propio inventario. Su SHA-256 es `d1235be309bbcded3d50ddd169c0732da359bbf33e993b2a436d53ca3ace5247`.
- [Programas, manifiestos y comprobadores](1167/CODE.sha256) de las dos ejecuciones, con 501 entradas. SHA-256 `4461620d79bfc90090b451cfedb45fe6fd33d13ee790eb2ab6d5784e09d92e19`.
- [Lista de raíces](1167/checker/roots.txt) con SHA-256 `aa554a914b99301b60072b9ab4b383b18f83adb7a7b44af8d74c57a697cd17c1`.
- [Inventario del recibo](COMPROBACION.sha256). Cubre este documento, la suma separada del archivo y los informes posteriores a su extracción. Se guarda fuera del tar para conservar inalterado el objeto comprobado.

## Dos sesiones y dos inventarios de entrada

| Control | Fuentes de las pruebas | Extracción final |
| --- | --- | --- |
| Aceptación | [f68bf003b965fa3570dff9e25b719592](1167/logs/acceptance.json) | [2815238e404469c25c22a71b3929e620](reproduccion/logs/acceptance.json) |
| Fecha y hora inicial UTC | 2026-12-24 16:27:36 | 2026-12-24 18:00:14 |
| Fecha y hora final UTC | 2026-12-24 17:39:21 | 2026-12-24 20:10:47 |
| Tiempo de las etapas, s | 4 304,367 | 7 832,159 |
| Tiempo del proceso exterior, s | 4 305,47 | 7 832,97 |
| Máximo de memoria residente según el proceso exterior, bytes | 6 225 592 320 | 6 197 542 912 |
| Etapas con salida 0 | 29 de 29 | 29 de 29 |
| Inventario de entrada | [504 entradas](1167/evidence/core/INPUT.sha256) | [706 entradas](1167/SHA256SUMS) |
| Registro del proceso | [Primero](1167/evidence/core/runner.log) | [Segundo](reproduccion/runner.log) |
| Inventario de registros | [Primero](1167/logs/reports.json) | [Segundo](reproduccion/logs/reports.json) |

La primera entrada comprende el programa y tres archivos auxiliares. Su manifiesto tiene SHA-256 `94aca0a543f740b005c83eb0715d744ee2d3c8360e2d9831aaec284c80a50b8b`. La entrada final añade documentación, manuscritos, controles auxiliares e informes canónicos. En ambas pruebas el verificador copió las fuentes a un árbol limpio, sin objetos de compilación anteriores del proyecto. Se utilizaron los mismos compiladores y cachés fijadas de dependencias, un hilo de Lean y dos trabajos de Cargo. La ejecución en otro equipo y la instalación sin cachés no se han probado aquí. El máximo de memoria comunicado por `time -l` no mide la suma simultánea de toda la máquina.

### Qué coincide

[El comparador](reproduccion/contraste.py) reconstruye el cotejo a partir de los registros conservados. Exige sesiones distintas, huellas de entrada, órdenes de cada etapa, códigos de salida, cobertura e identidad de las firmas. El SHA-256 del [registro de tipos](reproduccion/logs/signatures.log) es `0e7c5b172b0dcaf813fc4f751a10d4615c3ad24b8661728423a4134ff73d7c86`.

* [Lean desde el entorno vacío](reproduccion/logs/fresh.log) reconstruyó 29 041 declaraciones. El [grafo](reproduccion/logs/graph/summary.json) tiene 893 432 aristas distintas con etiqueta. Se comparó el contenido descomprimido de todas las aristas. [leanchecker](reproduccion/logs/leanchecker.log) repitió 449 módulos del proyecto y 503 externos, 952 en total.
* [Lean4Lean de referencia](reproduccion/logs/lean4lean-original.log) y [estricto](reproduccion/logs/lean4lean-strict.log) cubrieron 28 946 nombres tras desplegar dos anotaciones de parámetros. La [explicación del alcance](1167/CONFIANZA.md) detalla los 95 nombres de diferencia y las ocho discrepancias en ejemplos locales de conversión.
* [nanoda](reproduccion/logs/nanoda.log) comprobó 29 041 declaraciones de la exportación original. [La ficha de exportación](reproduccion/logs/nanoda-export.json) registra 4 957 109 expresiones. El SHA-256 de la exportación coincide en ambas sesiones, `8ecf48603ce2dc1f2cd4e5d6c19e02d9eb055eb11d2c2063166396e5f879ea3c`.
* La [matriz de la segunda ejecución](reproduccion/logs/mutations/MUTACIONES.tsv) reproduce 38 controles aceptados, 118 rechazos previstos y 12 pruebas semánticas. [Cero omisiones, inconclusos o errores del ensayo](reproduccion/logs/mutations/counts.json). El [puente de versiones](reproduccion/logs/bridge.log) volvió a verificar las dos igualdades y a rechazar el último teorema alterado.
* Se ejecutó también [Applications.lean](1167/examples/Applications.lean) sobre la biblioteca recién compilada. La salida completa coincidió con el [registro de los cinco ejemplos](1167/examples/Applications.log). Es un control de reutilización, separado de las 245 raíces.


### Qué varía

De los 84 registros censados en cada sesión, 47 son idénticos byte a byte. El [cotejo en JSON](reproduccion/cotejo.json) enumera los 37 que cambiaron y compara los tiempos de cada etapa. Entre las salidas directas de las 29 etapas se observan diferencias en `build` y `leanchecker`. La opción `--explain` controla las diferencias de este par de ejecuciones.

| Archivos que cambiaron | Diferencia observada |
| --- | --- |
| 29 fichas de etapa y [run.json](reproduccion/logs/run.json) | Sesión, horas, duraciones y máximos de memoria. Cambian también el tamaño y las huellas de las dos salidas directas distintas. |
| [build.log](reproduccion/logs/build.log) | Al agrupar por módulo y separar contadores, orden y tiempo de Lake, los 952 bloques de mensajes coinciden, incluidos los avisos. |
| [leanchecker.log](reproduccion/logs/leanchecker.log) | Solo cambian las duraciones de cada grupo. Se conserva incluso el orden de repetición. |
| Dos registros de Lean4Lean y uno de nanoda | Las fechas u horas de la cabecera, los tiempos internos de Lean4Lean y los identificadores numéricos de los hilos de nanoda en los rechazos deliberados. Se conservan los diagnósticos. |
| [coverage.json](reproduccion/logs/coverage.json) | Cambian las huellas de esos tres registros y la del inventario de módulos. |
| [modules.tsv](reproduccion/logs/graph/modules.tsv) | 21 huellas de objetos de Lean. La comprobación de los binarios originales se detalla a continuación. |

Las huellas de los ejecutables y configuraciones registrados por los controladores coincidieron. En cada sesión dos hilos de nanoda señalaron el error de tipo y uno señaló el error de argumento. El recuento refleja dos ensayos por sesión.

En los 1 476 módulos inventariados las huellas de fuente coinciden. En 21 objetos `.olean` del proyecto varía únicamente el nombre absoluto de la fuente incrustado en el archivo. [La comparación binaria](reproduccion/objetos.py) comprueba el SHA-256 de los dos objetos sin transformar y exige que sustituir en memoria una única ruta por la otra reproduzca el archivo opuesto en las dos direcciones. [La tabla](reproduccion/objetos.tsv) registra posiciones y huellas, sin incluir las rutas locales privadas ni los binarios. Este último contraste requiere conservar los dos directorios de trabajo originales. Las demás comparaciones del recibo se pueden repetir con los archivos entregados.

El controlador sustituye prefijos de ruta por identificadores genéricos al generar registros y conserva la huella de cada salida previa. En los registros exteriores se ocultó solo la ruta hasta el directorio de informes. Los registros de las etapas se conservan tal como los escribió el controlador.

### Correcciones y alcance del recibo

La relectura de una extracción preliminar detectó dos errores de transcripción en [DEPENDENCIAS.md](1167/DEPENDENCIAS.md#L56). Comparten 11 270 declaraciones las dos pruebas negativas, la de grado finito y la de supercompacidad plena. Hay 1 279 marcas de instancia en el grafo. Se interrumpió aquella compilación, que **no cuenta** como aceptación. Se corrigieron los dos dígitos, se recalculó el inventario y se hizo la segunda verificación completa a partir de otra extracción. El archivo definitivo se identifica por el SHA-256 de esta página. [El control de cifras](reproduccion/cifras.py) lee el grafo por separado y coteja las tablas, las intersecciones y las tres vistas del mapa.

En el primer intento de preparar este recibo, el script presentó el grafo sin el prefijo `logs/` al control de rutas permitidas. Este lo rechazó antes de copiar los registros. Se corrigió el cálculo de la ruta relativa al directorio del recibo y se comprobó que la regla seguía rechazando cuatro nombres incorrectos. Este incidente fue posterior a las dos aceptaciones y no alteró las pruebas ni los informes.

## Cómo contrastarlo

En la carpeta que contiene este documento, con Python 3.10 o posterior, los siguientes comandos leen archivos locales. El comparador verifica números e identidad de registros, sin ejecutar Lean.

~~~sh
set -e
shasum -a 256 -c 1167-private-4461620d79bf.tar.gz.sha256
shasum -a 256 -c COMPROBACION.sha256
python3 -B reproduccion/contraste.py --explain
python3 -B reproduccion/cifras.py --grafo reproduccion/logs/graph
~~~

Para comprobar el paquete desde otra extracción en una carpeta nueva, usar los [requisitos y opciones de red](1167/REPRODUCE.md#L11-L56). Si no se proporcionan los suministros fijados de antemano, la verificación descarga dependencias públicas.

~~~sh
set -e
shasum -a 256 -c 1167-private-4461620d79bf.tar.gz.sha256
carpeta=$(mktemp -d ./ensayo-1167.XXXXXXXX)
tar -xzf 1167-private-4461620d79bf.tar.gz -C "$carpeta"
cd "$carpeta/1167"
shasum -a 256 -c SHA256SUMS
bash verify.sh
~~~

Se debe obtener código 0 y una línea final `ACCEPTED` con una sesión nueva y 245 raíces. La [tabla por afirmación](1167/COBERTURA.tsv) indica los supuestos y el [dictamen](1167/DICTAMEN.md#L105) delimita la interpretación y las decisiones de autor. Todo lo anterior es una comprobación local en el mismo ordenador, sin revisión humana ni certificación editorial.
