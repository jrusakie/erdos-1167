# Comprobaciones que puedes hacer tú

No hace falta saber matemáticas. Hay cuatro tipos de comprobación:

- mirar una página web y ver que dice lo esperado;
- abrir un PDF por una página y encontrar una frase;
- ejecutar un programa y leer la última línea;
- leer el veredicto de los revisores.

Si algo no coincide, conviene no enviar nada hasta aclararlo.

## 1. Nadie se nos ha adelantado (10 minutos, justo antes de enviar)

| Dónde | Qué debe verse |
|---|---|
| https://erdosproblemaday.com/problem/1167 | «OPEN» y, en «Attempts», «NOBODY HAS SENT US AN ATTEMPT YET». Si aparece un intento, ábrelo y comprueba que no demuestra lo mismo. |
| https://erdosproblemaday.com/submissions | Busca «#1167» con Cmd+F. No debe haber ningún envío sobre el 1167. |
| https://mathmining.xyz | Busca «1167». No debe haber ninguna gema para el 1167. |
| https://www.erdosproblems.com/1167 | Esta página pide a los agentes de IA que no la lean, así que solo la puedes mirar tú. Desde octubre de 2026 no muestra estados ni comentarios; basta con ver que no hay ningún texto nuevo que diga que está resuelto. |
| https://github.com/dotcsv/ErdosProblems/tree/main/problems | No debe haber una carpeta «1167». DotCSV trabaja en problemas vecinos (1168, 1218…) y es quien más probablemente se nos adelantaría. |
| https://github.com/1337isnot1337/solved-conjectures/issues/1091 | Es una reserva del 1167 hecha por otra persona el 27-11-2026. Debe seguir sin una solución publicada. |
| https://github.com/search?q=erdos+1167&type=repositories | Solo plantillas o fichas vacías, ninguna solución. |

## 2. Cada cita dice lo que afirmamos

Basta con abrir el PDF por la página indicada y encontrar la frase. Las fórmulas del PDF
están en tipografía matemática. Las de esta lista son una transcripción aproximada, así que
compara la forma y no cada símbolo.

### El libro de 1984 (Erdős, Hajnal, Máté y Rado, «EHMR84»)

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

### Los artículos de 1965 y 1971

| Dónde | Frase que debe aparecer | Para qué la usamos |
|---|---|---|
| https://users.renyi.hu/~p_erdos/1965-14.pdf, página 26 del PDF (118 de la revista) | «to show that for r ≥ 2 and a ≥ ℵ₀ the relation a ↛ (b_ν)^r implies 2^a ↛ (b_ν+1)^{r+1}. However, we can prove this only under some restrictions» | Es el propio problema 1167. |
| https://users.renyi.hu/~p_erdos/1971-28.pdf, página 4 del PDF (20 de la revista) | «The most difficult case is when r = 2, one b_ν is singular and the others are finite.» | El caso de r = 2 que sigue abierto, que contiene el problema 1218. |

### Las páginas web

| Dónde | Qué debe verse |
|---|---|
| https://erdosproblemaday.com/submission/wzv9xk | El envío de DotCSV sobre el 1218, con el veredicto «PARTIAL». Lo citamos como trabajo ajeno. |
| https://erdosproblemaday.com/problem/1219 | «PROVED» y «LEAN». Su pregunta es otra relación, que demostró Shelah en 1975. |
| https://www.erdosproblems.com/1219 (solo tú) | La nota «Komjáth [Ko25b] notes that Hajnal conjectured … which remains open.» Es la conjetura de Hajnal, que citamos como abierta. |
| https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1167.lean | El enunciado formal que usamos: `theorem erdos_1167`, con `2 ≤ r`, `2 ≤ γ` y `(r : Cardinal.{u}) < κ α`. |

## 3. El programa de comprobación

Necesitas un Mac con la Terminal. Python 3 ya viene instalado.

1. Descarga el repositorio: botón verde «Code» → «Download ZIP» en GitHub, y descomprímelo.
2. Abre la Terminal y escribe `cd ` (con un espacio). Arrastra la carpeta descomprimida
   a la ventana y pulsa Intro.
3. Escribe `python3 checks/theorem_a_finite.py` y pulsa Intro.
4. Tarda alrededor de un segundo. La última línea debe ser `all assertions passed`.
5. Opcional: `python3 checks/theorem_a_finite.py --exhaustive` tarda unos 5 minutos y
   debe acabar igual.

El programa no demuestra el teorema. Repite sus pasos en millones de casos pequeños y
comprueba que ninguno falla.

## 4. Los revisores independientes

Cada versión de `proof.md` la revisó una instancia distinta de Claude. Solo recibió el
texto de la prueba y los PDF, con el encargo de intentar romperla.

- [`notes/review1.md`](notes/review1.md): primera versión. Señaló un problema serio de
  cita y varios menores. Todos se corrigieron; el detalle está en el §5.1 de `RESEARCH.md`.
- [`notes/review2.md`](notes/review2.md): segunda versión. Su veredicto, al final, dice que
  todos los resultados marcados como demostrados son correctos, pero que varias etiquetas
  de «nuevo» no lo eran. Se corrigieron, y entonces apareció el resultado nuevo de verdad
  (el Teorema A).
- [`notes/review3.md`](notes/review3.md): revisión del Teorema A y de sus consecuencias.
  No encontró ningún error matemático. Pidió precisar qué parte exacta es nueva, citar un
  resultado parecido del libro (p. 145) y dar la fuente de un lema conocido. Todo se hizo;
  el detalle está en el §5.4 de `RESEARCH.md`.

## 5. Qué es nuestro y qué no

- **Nuestro:**
  - el Teorema A, una herramienta nueva que convierte un tipo de ordenación en un
    resultado sobre tríos;
  - sus consecuencias, que resuelven dos problemas que el libro de 1984 dejó abiertos
    (40.4 y 40.6(ii));
  - con ello, dos avances en el 1167. En r = 3 cierra el caso que el libro de 1984 dejaba
    abierto para todos los cardinales singulares salvo dos familias (los de cofinalidad ω,
    como ℵ_ω, y los de cofinalidad débilmente compacta). En r = 2 añade un caso nuevo. El
    resto de lo que se demuestra en `proof.md` ya se conocía, y allí está marcado así.
- **No es nuestro:** los casos que ya resolvió el libro de 1984, las herramientas citadas y
  el resultado de DotCSV sobre el 1218.
- **Sigue abierto:** el problema completo. En r = 3 queda un caso concreto. En r = 2 queda
  el caso que contiene el problema 1218, abierto desde 1965.

## 6. Lean

No hay formalización en Lean. El Teorema A podría formalizarse, pero sería un trabajo de
días y no hace falta para el envío.
