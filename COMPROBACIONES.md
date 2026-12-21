# Comprobaciones que puedes hacer tú

No hace falta saber matemáticas. Son comprobaciones de dos tipos. Unas consisten en mirar
una página web y ver que dice lo esperado. Otras consisten en abrir un PDF por una página y
encontrar una frase. Si algo no coincide, conviene no enviar nada hasta aclararlo.

## 1. Nadie se nos ha adelantado (5 minutos, justo antes de enviar)

| Dónde | Qué debe verse |
|---|---|
| https://www.erdosproblems.com/1167 | Abajo, «Proof claims (0)». «This page was last edited 01 September 2026» o una fecha sin cambios de estado. No debe haber un apartado nuevo que diga que está resuelto. |
| https://erdosproblemaday.com/submissions | Busca «1167» con Cmd+F. No debe haber ningún envío sobre el problema 1167. |
| https://mathmining.xyz | Busca «1167». No debe haber ninguna medalla otorgada para el 1167. |
| https://github.com/search?q=erdos+1167&type=repositories | Solo plantillas o fichas vacías, ninguna solución. |
| https://www.erdosproblems.com/1218 | Debe seguir abierto, sin «Recent developments». Es uno de los problemas que el nuestro contiene. |

## 2. Cada cita dice lo que afirmamos

Basta con abrir el PDF por la página indicada y encontrar la frase. Las fórmulas del PDF
están en tipografía matemática. Las de esta lista son una transcripción aproximada, así que
compara la forma y no cada símbolo.

### Erdős–Hajnal–Rado 1965 («EHR65»)

PDF: https://users.renyi.hu/~p_erdos/1965-14.pdf. La página de la revista es la página del
PDF más 92.

| Página (PDF) | Frase que debe aparecer | Para qué la usamos |
|---|---|---|
| 118 (26) | «to show that for r ≥ 2 and a ≥ ℵ₀ the relation a ↛ (b_ν)^r implies 2^a ↛ (b_ν+1)^{r+1}. However, we can prove this only under some restrictions» | Es el propio problema 1167. |
| 120 (28) | «13. 6. (a). Let either (i) r ≥ 3 and [X]^r ⊂ K or (ii) r ≥ 4 and \|X\| ≥ r+1; [X]^r ⊂ K₀₁₀ + K. Then [X]^r ⊂ K_{s,..,s} for some s < 2.» | Herramienta (C8). |
| 120 (28) | «13. 7. Let X ⊂ V and \|X\| = b ≥ ℵ₀. Then there are a set X′ … and a number t < 2 with [X′]^r ⊂ K_{t,..,t}, provided … (c) r ≥ 4 and [X]^r K₀₁₀ = ∅.» | Herramienta (C8). |
| 124 (32) | «THEOREM 11. 2^a ↛ (a⁺, r+1)^r for a ≥ ℵ₀; r ≥ 3.» | Herramienta (C1). |
| 125 (33) | «LEMMA 5B. Let a ≥ ℵ₀; m ≥ 2 … r ≥ 4; there is ν < m with b_ν = b′_ν. Let a ↛ (b_ν)^{r−1}. Then 2^a ↛ (b_ν+1)^r.» | Herramienta (C6). |
| 126 (34) | «LEMMA 5D. Let r ≥ 4 and a ≥ ℵ₀ … c_r = 2^{r−1} + 2^{r−2} − 4 … Then 2^a ↛ ((r+1)_{c_r}, (b_ν+1)_{ν<m})^r.» | Herramienta (C7). |
| 127 (35) | «LEMMA 5E. … b_ν = b′_ν for at least one ν < m. Let a ↛ (b_ν)². Then 2^a ↛ (4, (b_ν+1)_{ν<m})³.» | Herramienta (C5). |
| 128 (36) | «Now we are going to discuss two theorems which we cannot prove without using (∗).» y debajo «(∗) THEOREM 13. Let a > a′. Then a⁺ ↛ (a, 5)⁴.» | Nuestro Teorema 6 es este teorema sin la hipótesis (∗), que es la hipótesis del continuo generalizada. La coloración (16) de esa página es la misma que usamos. |
| 129 (37) | «\|Y\| ≤ 2^{a_ϱ} = a_ϱ⁺ < a which is a contradiction» | Es el único paso donde ellos usan (∗). Nosotros lo sustituimos por el Lema 3. |
| 129 (37) | «(∗) THEOREM 14. Let a > a′ and c = a′⁻. Then a⁺ ↛ (a, (4)_c)³.» | Versión con (∗) de un resultado que citamos. |
| 117 (25) | «(∗) THEOREM 10. Let a > a′ > ℵ₀.» | Explica por qué no citamos este teorema: no cubre el caso que necesitamos. |

### Erdős–Hajnal 1971 («ErHa71»)

PDF: https://users.renyi.hu/~p_erdos/1971-28.pdf, página 20 de la revista (página 4 del
PDF).

| Frase que debe aparecer | Para qué la usamos |
|---|---|
| «Problem 2 (Erdős, Hajnal, Rado). Assume 2 ≤ r < ℵ₀, a ≥ ℵ₀ … Does then 2^a ↛ (b_ν + 1)^{r+1} hold?» | Es el problema 1167. |
| «The most difficult case is when r = 2, one b_ν is singular and the others are finite. In this case, we cannot prove the statement even assuming G.C.H. (see Problem 1).» | El caso que tratamos en el Teorema 13. |
| «Problem 1. Assume G.C.H. ℵ_{ω_{ω+1}+1} ↛ (ℵ_{ω_{ω+1}}, (4)_{ℵ₀})³?» | Es el problema 1218, contenido en el nuestro. |

### Erdős–Hajnal–Máté–Rado 1984 («EHMR84», el libro)

PDF: https://real-eod.mtak.hu/15973/ (botón de descarga; ocupa 128 MB). La página del
libro es la página del PDF menos 2.

| Página (PDF) | Frase que debe aparecer | Para qué la usamos |
|---|---|---|
| 110 (112) | «THEOREM 20.2 (Erdős–Hajnal–Rado [1965]). Assume κ is a singular cardinal such that 2^κ = κ⁺.» | Herramienta (C11). |
| 132 (134) | «LEMMA 24.1 (Negative Stepping-up Lemma). Let r ≥ 3 be an integer … provided at least one of the conditions a), b), c), d) or e) holds» | Herramienta (C4): los cinco casos ya conocidos. |
| 141 (143) | «COROLLARY 25.5. Let κ ≥ ω be such that κ ↛ (κ)²₂. Then …» | Mostrar que nuestro Teorema 6 no estaba ya en el libro. |
| 142 (144) | «We do not know whether (7) can be strengthened to …» y, más abajo, la relación (11) | Herramienta del Teorema 13, caso 3. |
| 144 (146) | «COROLLARY 25.7. Let κ ≥ ω and 2^ρ ≥ cf(κ). Then 2^κ ↛ (κ, (4)_ρ)³.» | Es nuestro Teorema 12; lo damos como conocido. |
| 144 (146) | «Problem 25.8. Assume GCH.» … «but Lemma 24.1 is not applicable here to deduce (14).» | Es el problema 1218, contenido en el nuestro. |
| 245 (247) | «Problem 40.4.» | Otro problema abierto contenido en el nuestro (Prop. 16(b)). |
| 246 (248) | «The essential difference between (7) and (8) is that …» | Explica por qué el problema 40.4 es difícil. |
| 251 (253) | «Problem 40.6.» … «(7) implies (17) in view of (25.3) in Theorem 25.1.» … «(17) remains an open problem despite the relation …» | Otro problema abierto contenido en el nuestro (Prop. 16(c)). |

### Las páginas web

| Dónde | Frase que debe aparecer |
|---|---|
| https://www.erdosproblems.com/1167 | «In [EHMR84] they prove this when» seguido de los cinco casos conocidos. |
| https://www.erdosproblems.com/1219 | «Komjáth [Ko25b] notes that Hajnal conjectured … which remains open.» |

## 3. Los revisores independientes aprobaron

Cada versión de `proof.md` la revisó una instancia distinta de Claude, que solo recibió el
texto de la prueba y los PDF. Su encargo era intentar romperla.

- [`notes/review1.md`](notes/review1.md): primera versión. Empieza con «No he encontrado
  ningún resultado falso». Señaló un problema serio de cita y varios menores. Todos se
  corrigieron; el detalle está en el §5.1 de `RESEARCH.md`.
- [`notes/review2.md`](notes/review2.md): versión final. Su veredicto está al final del
  informe.

## 4. Lean

No hay Lean. Los resultados se apoyan en la maquinaria del artículo de 1965 (§13) y en
aritmética de cardinales singulares, y ninguna de las dos existe en Mathlib, la biblioteca
matemática de Lean. Formalizarlo sería un proyecto aparte de semanas.

## 5. Qué es nuestro y qué no

- **Nuestro:**
  - El Teorema 6: un resultado de 1965 que necesitaba una hipótesis extra, demostrado sin
    ella.
  - Lo que se deduce de él para r = 3: todos los casos salvo uno, y ese queda descrito con
    precisión.
  - El uso de una cota clásica para cerrar más casos de r = 2, el caso que Erdős y Hajnal
    llamaron «el más difícil».
  - La observación de que el problema contiene dos preguntas abiertas más del libro de 1984.
- **No es nuestro:** los cinco casos que ya resolvió el libro de 1984 y las herramientas
  citadas. También el Teorema 12, que creímos nuevo hasta encontrarlo en el libro.
- **Queda abierto:** el problema completo. Resolverlo exigiría resolver tres problemas que
  llevan abiertos desde 1984 (uno de ellos, desde 1965).
