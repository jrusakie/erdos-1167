# Comprobaciones que puedes hacer tú

No hace falta saber matemáticas. Hay cuatro tipos de comprobación:

- mirar una página web y ver que dice lo esperado;
- abrir un PDF por una página y encontrar una frase;
- ejecutar un programa y leer la última línea (la más importante es la de Lean, §6);
- leer el veredicto de los revisores.

Si algo no coincide, conviene no enviar nada hasta aclararlo.

**Qué afirmamos, en dos frases.** La pregunta del problema 1167 no se puede responder ni que sí ni que
no con los axiomas habituales de las matemáticas (ZFC). Hay un «universo» en el que la respuesta es no,
que construimos nosotros a partir de un tipo de infinito muy grande (un cardinal supercompacto), y otro
en el que la respuesta es sí, que sale de resultados ya publicados.

## 1. Nadie se nos ha adelantado (10 minutos, justo antes de enviar)

| Dónde | Qué debe verse |
|---|---|
| https://erdosproblemaday.com/problem/1167 | «OPEN» y, en los intentos, solo el nuestro del 22-12-2026 (`ce3qa3`, «UNVERIFIED»). Si aparece otro, ábrelo y comprueba que no demuestra lo mismo. |
| https://erdosproblemaday.com/submissions | Busca «#1167» con Cmd+F. Solo debe estar el nuestro. |
| https://mathmining.xyz | Busca «1167». No debe haber ninguna gema para el 1167. |
| https://www.erdosproblems.com/1167 | Esta página pide a los agentes de IA que no la lean, así que solo la puedes mirar tú. Desde octubre de 2026 no muestra estados ni comentarios; basta con ver que no hay ningún texto nuevo que diga que está resuelto. |
| https://github.com/dotcsv/ErdosProblems/tree/main/problems | No debe haber una carpeta «1167». DotCSV trabaja en problemas vecinos (1168, 1218…) y es quien más probablemente se nos adelantaría. |
| https://github.com/1337isnot1337/solved-conjectures/issues/1091 | Es una reserva del 1167 hecha por otra persona el 27-11-2026. Debe seguir sin una solución publicada. |
| https://github.com/search?q=erdos+1167&type=repositories | Solo plantillas o fichas vacías, ninguna solución. |
| https://zenodo.org/search?q=%22Problem%201167%22 | Solo tres textos de Yi Yu del 1-12-2026 sobre casos parciales. Los tres dicen «The full problem remains open». No debe haber otro más reciente que diga que lo resuelve. |

## 2. Cada cita del resultado principal dice lo que afirmamos

Basta con abrir el PDF por la página indicada y encontrar la frase. Las fórmulas del PDF
están en tipografía matemática. Las de estas listas son una transcripción aproximada, así que
compara la forma y no cada símbolo.

**El libro de 1984** (Erdős, Hajnal, Máté y Rado, «EHMR84»): https://real-eod.mtak.hu/15973/ (botón de
descarga; ocupa 128 MB). **La página del PDF es la página del libro más 2.**

| Página del libro (del PDF) | Frase que debe aparecer | Para qué la usamos |
|---|---|---|
| 144 (146) | «We do not know whether the condition» y, poco después, «can be replaced by the weaker condition» | La pregunta que los autores dejaron abierta. Nuestro contraejemplo la responde. |
| 110 (112) | «THEOREM 20.2. (ERDŐS–HAJNAL–RADO [1965])» | Herramienta del contraejemplo. |
| 132 (134) | «LEMMA 24.1 (Negative Stepping-up Lemma)» y, justo antes, «Note that + always means cardinal addition» | Los casos del 1167 que ya se conocían. |
| 233 (235) | «the only problem remaining open with GCH is of the type given in Problem 25.8» | Por qué, en el lado positivo, solo faltaba un caso. |
| 260 (262) | «If (Exception 3) holds then we do not know whether or not (□) holds even in case r = 3» | Ese caso. |
| 109 (111) y 138 (140) | «COROLLARY 19.8» y «THEOREM 25.1» | Herramientas del lado positivo. |

**Los artículos de 1965, 1971 y 1974, y la lista de 2025:**

| Dónde | Frase que debe aparecer | Para qué la usamos |
|---|---|---|
| https://users.renyi.hu/~p_erdos/1965-14.pdf, página 26 del PDF (118 de la revista) | «However, we can prove this only under some restrictions» | Es el propio problema 1167. |
| El mismo, página 39 del PDF (131 de la revista) | «We conjecture that (5) is false when (6) holds» | La conjetura de 1965 a la que equivale el 1167 cuando se supone la hipótesis del continuo generalizada. |
| https://users.renyi.hu/~p_erdos/1971-28.pdf, página 4 del PDF (20 de la revista) | «The most difficult case is when r = 2, one b_ν is singular and the others are finite.» | El caso más difícil según Erdős y Hajnal. Nuestro contraejemplo es de ese tipo. |
| https://users.renyi.hu/~p_erdos/1974-36.pdf, página 6 del PDF (274 de la revista) | «Problem 17. A positive answer cannot be proved» | Ya sabían que una pregunta hermana (otra relación) no se puede demostrar. Lo decimos en el envío. |
| El mismo, página 1 del PDF (269 de la revista) | «The status of Problems 1–5 concerning the ordinary partition symbol for cardinals did not change.» | El 1167 es el Problema 2, así que esa nota no lo resolvía. |
| https://kope.web.elte.hu/html/p78.pdf, página 2 | «Problem 2. (Erdős, Hajnal, Rado)» y «reports on the following special cases already proved» | La lista actualizada de Komjáth (2025) solo recoge los casos conocidos del 1167. |

**Las páginas web:**

| Dónde | Qué debe verse |
|---|---|
| https://erdosproblemaday.com/submission/wzv9xk | El envío de DotCSV sobre el 1218, con el veredicto «PARTIAL». El lado positivo usa su teorema, y lo decimos. |
| https://arxiv.org/abs/2009.12774 | El artículo de Benhamou y Gitik que describe la herramienta de «forcing» que usamos. |
| https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1167.lean | El enunciado formal que usamos: `theorem erdos_1167`, con `2 ≤ r`, `2 ≤ γ` y `(r : Cardinal.{u}) < κ α`. |

## 3. Los programas de comprobación

Necesitas la Terminal de tu Mac, que ya tiene Python 3.

1. Descarga el repositorio: botón verde «Code» → «Download ZIP» en GitHub, y descomprímelo.
2. Abre la Terminal y escribe `cd ` (con un espacio). Arrastra la carpeta descomprimida
   a la ventana y pulsa Intro.
3. Copia y pega estas órdenes, una a una. Cada una tarda menos de un minuto.

| Orden | Qué debe verse |
|---|---|
| `python3 checks/review4/check_inference.py` | Cuatro líneas que acaban en «OK» |
| `python3 checks/review5/2_transfer.py` | La primera línea acaba en «failures 0» |
| `python3 checks/review5/3_niveles.py` | En la primera línea, «nonzero 0» antes de la barra; la última acaba en «failures 0» |
| `python3 checks/review6/gch_check.py` | Una línea que empieza por «tests 1687313», y ninguna que diga «PROBLEM» |
| `python3 checks/review6/finite_check.py` | «positive homogeneous: 0» y dos líneas que acaban en «ok» |
| `python3 checks/review7/closure.py` | En la línea que empieza por «Claim», «'triples': 680, 'not reduced to 0': 0» |
| `python3 checks/zfc_results_theorem_a.py` | La última línea es «all assertions passed» |

Los programas no demuestran el teorema. Repiten sus pasos en casos pequeños y
comprueban que ninguno falla. Son anteriores a la comprobación con Lean (§6), que es mucho más fuerte.

## 4. Los revisores independientes

Cada prueba la revisó una instancia distinta de Claude, con el encargo de intentar romperla. Ninguna
era de otra empresa, y no la ha revisado ninguna persona experta. Eso está dicho en el envío.

Resultado principal:
- [`notes/review4.md`](notes/review4.md): el contraejemplo, sobre todo la parte de «forcing». En
  «Veredicto» dice «La prueba es correcta».
- [`notes/review5.md`](notes/review5.md): el contraejemplo, sobre todo la parte combinatoria. Dice lo
  mismo.
- [`notes/review6.md`](notes/review6.md): el lado positivo. Dice «CORRECT AFTER SMALL FIXES. No FATAL and
  no MAJOR finding». Los arreglos están hechos.
- [`notes/review7.md`](notes/review7.md): el texto del envío, juzgado como lo haría la web. Su veredicto es
  «VERIFIED», sin fallos graves. Pidió cinco mejoras menores y nueve detalles; están hechos.

Resultados parciales en ZFC: [`notes/review1.md`](notes/review1.md), [`review2.md`](notes/review2.md) y
[`review3.md`](notes/review3.md). El detalle de lo que se corrigió está en el §5 de `RESEARCH.md`.

## 5. Qué es nuestro y qué no

- **Nuestro:** el contraejemplo (`counterexample.md`), y con él la respuesta de que el problema 1167 no
  se puede decidir. También los resultados parciales de `zfc-results.md` marcados como nuevos.
- **No es nuestro:** en el lado positivo (`positive.md`), los resultados de 1965 y de 1984 y el teorema
  de DotCSV. Nuestro es solo el trabajo de juntarlos y escribir la prueba completa.
- **Sigue abierto:** el problema 1218, que es la misma pregunta con una hipótesis más (la hipótesis del
  continuo generalizada). En nuestro universo esa hipótesis es falsa, así que no lo resolvemos.

## 6. La comprobación por ordenador (Lean)

Es la más importante. Lean es un programa que comprueba demostraciones paso a paso: si un paso no se sigue de
los anteriores, da un error. Casi toda la prueba está escrita en Lean (unas 12.500 líneas, en la carpeta `lean/`).

En la Terminal de tu Mac, donde Lean ya está instalado:

```
cd ~/Documents/Erdos1167/lean
~/.elan/bin/lake build
~/.elan/bin/lake env lean Check.lean
```

- La segunda orden debe acabar en «Build completed successfully».
- La tercera debe escribir diecisiete frases que acaban en «depends on axioms: [propext, Classical.choice, Quot.sound]».
  Son los tres axiomas habituales de Lean. Si apareciera `sorryAx`, habría un hueco; no debe aparecer.

**Lo que Lean no comprueba.** Quedan unas tres páginas escritas a mano (`proof.md`, secciones 3, 4 y 5): cómo se elige el primer universo y
el paso de un universo a otro. Son argumentos habituales en esta parte de las matemáticas, y es lo que tiene que leer un revisor. Se apoyan en
teoremas conocidos de Laver, Gödel y Jensen.

## Anexo. Citas de los resultados parciales en ZFC

Solo hacen falta si más adelante envías los resultados parciales de `zfc-results.md`.

#### El libro de 1984 (Erdős, Hajnal, Máté y Rado, «EHMR84»)

PDF: https://real-eod.mtak.hu/15973/ (botón de descarga; ocupa 128 MB). **La página del
PDF es la página del libro más 2.**

| Página del libro (del PDF) | Frase que debe aparecer | Para qué la usamos |
|---|---|---|
| 245 (247) | «A typical problem that remains open is the following: Problem 40.4.» | El Problema 40.4. Nuestro envío de r = 2 lo resuelve. |
| 246 (248) | «The essential difference between (7) and (8) is that» | El libro explica por qué ℵ_ω y ℵ_{ω₁} se comportan distinto. Nuestro teorema aprovecha esa diferencia. |
| 251 (253) | «We now formulate two typical problems that remain open: Problem 40.6.» | El Problema 40.6. Nuestro envío de r = 3 resuelve su parte (ii). |
| 251 (253) | «(17) remains an open problem despite the relation» | Muestra que este caso del 1167 estaba abierto. |
| 251 (253) | «The next result answers a slightly simpler question than that asked in Problem 40.4» | Lo más que demostró el libro: una versión más débil. |
| 251 (253) | «In fact, (7) implies (17) in view of (25.3) in Theorem 25.1.» | La vía que usamos para pasar de r = 2 a r = 3. |
| 256 (258) | «(Exception 2) leads to Problem 40.6.» | El caso que seguía abierto en r = 3 antes de este trabajo. |
| 132 (134) | «LEMMA 24.1 (Negative Stepping-up Lemma)» | Los casos del 1167 que ya se conocían. |
| 115 (117) | «COROLLARY 21.3» y, en el enunciado, «is established by an ordered set» | Herramienta. |
| 117 (119) | «a theorem of Shelah (see Corollary 27.4 below) says that» | Explica por qué nuestro método no llega al caso ℵ_ω. |
| 138 (140) | «THEOREM 25.1. Let κ, λ ≥ ω and τ ≥ 2 be cardinals» | Herramienta. |
| 172 (174) | «THEOREM 29.6» y, en la lista, «(iii) There is an ordered set» | Herramienta (cardinales inaccesibles). |
| 249 (251) | «LEMMA 40.5» | Herramienta del caso r = 3. |
| 145 (147) | «COROLLARY 25.9» y, debajo, «is not applicable here, and fails to confirm the expected relation» | El resultado ya conocido que más se parece al nuestro: lo consigue, pero con colores de más. Nuestro teorema los quita. |
| 229 (231) | «37. SIERPIŃSKI PARTITIONS» | El libro estudia la misma condición que nuestro Teorema A, pero solo para parejas. |
| 98 (100) | «COROLLARY 17.6» | Un lema que usamos (el 11A) ya estaba aquí. Lo citamos como conocido. |
| 222 (224) | «(14) is sufficient for (15) to hold provided» | Contiene otro lema nuestro (el 11). Por eso el Teorema 13 no se presenta como nuevo. |

#### Los artículos de 1965 y 1971

| Dónde | Frase que debe aparecer | Para qué la usamos |
|---|---|---|
| https://users.renyi.hu/~p_erdos/1965-14.pdf, página 26 del PDF (118 de la revista) | «to show that for r ≥ 2 and a ≥ ℵ₀ the relation a ↛ (b_ν)^r implies 2^a ↛ (b_ν+1)^{r+1}. However, we can prove this only under some restrictions» | Es el propio problema 1167. |
| https://users.renyi.hu/~p_erdos/1971-28.pdf, página 4 del PDF (20 de la revista) | «The most difficult case is when r = 2, one b_ν is singular and the others are finite.» | El caso de r = 2 que sigue abierto, que contiene el problema 1218. |

#### Las páginas web

| Dónde | Qué debe verse |
|---|---|
| https://erdosproblemaday.com/submission/wzv9xk | El envío de DotCSV sobre el 1218, con el veredicto «PARTIAL». Lo citamos como trabajo ajeno. |
| https://erdosproblemaday.com/problem/1219 | «PROVED» y «LEAN». Su pregunta es otra relación, que demostró Shelah en 1975. |
| https://www.erdosproblems.com/1219 (solo tú) | La nota «Komjáth [Ko25b] notes that Hajnal conjectured … which remains open.» Es la conjetura de Hajnal, que citamos como abierta. |
| https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1167.lean | El enunciado formal que usamos: `theorem erdos_1167`, con `2 ≤ r`, `2 ≤ γ` y `(r : Cardinal.{u}) < κ α`. |
