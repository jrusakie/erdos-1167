# Review 3 (independent, hostile referee) — verbatim

(`proof.md` here is the file that has been called `zfc-results.md` since 2026-12-22.)

Delegated review (Claude Opus 5.5, maximum effort), 2026-12-21. The reviewer received only
`proof.md` and the sources folder, read-only, and wrote only in `sources/review3/` (not in the
repository). The report is reproduced below verbatim, in Spanish, as written, except that
local absolute paths have been shortened to paths relative to the repository (links of the
form `proof.md:N` are shown as plain text).

Line numbers refer to `proof.md` at commit `e7224f2`. The commit hashes quoted by the
reviewer (`f440d1f`, `fddec65`, `dc65466`) are from before a history rewrite that only
removed local paths from `notes/review1.md`; in the published history they are `3c7e82c`,
`b16a1be` and `e7224f2` (same times: 20:02, 20:05, 20:24). The findings were applied in the
next commit; see RESEARCH.md §5.4.

---

## Informe de revisión: Erdős #1167, `proof.md` en HEAD `dc65466`

**Conclusión:** no he encontrado ningún error matemático. El Teorema A es correcto: lo rehíce paso a paso y lo comprobé con pruebas finitas exhaustivas sin encontrar ningún hueco. Lema B, Teorema C, Corolario D, Lema 11A, Teorema 9, Corolario F y Proposición 16 también son correctos. No hay hallazgos MAJOR. Hay 3 MINOR: alcance exacto de la novedad, un antecedente sin citar y una fuente que falta. Hay además 6 NIT.

**Aviso de versión.** El repositorio cambió mientras revisaba (commits f440d1f a las 20:02, fddec65 a las 20:05 y dc65466 a las 20:24). Reconstruí desde el registro la versión que leí y la comparé con HEAD. En proof.md solo cambiaron dos cosas:
- el párrafo de la comprobación por ordenador (líneas 353–364);
- una nota sobre el #1219 (líneas 776–779).

Retiro tres hallazgos preliminares que esos commits ya resolvieron: la remisión a «RESEARCH.md (§3)», la búsqueda bibliográfica que faltaba en RESEARCH.md §2 y el desfase de README.md y COMPROBACIONES.md.

### 1. Veredicto por resultado

| Resultado | Veredicto |
|---|---|
| In-order y Fact N | correcto |
| Teorema A | correcto |
| Lema B (a) y (b) | correcto |
| Teorema C (i) y (ii) | correcto; (ii) sigue el coloreado de EHMR84 Thm 25.1 (3), pp. 138–140 |
| Corolario D | correcto |
| Observaciones tras D, incluida la del Thm 41.1 | correctas (NIT N4) |
| Teorema 9 (enunciado y pasos 1–11) | correcto; (★★) es exactamente lo que queda |
| Lema 11A | correcto, pero es conocido (M3) |
| Corolario F (a) y (b) | correcto; la novedad está sobredimensionada (M1) |
| Proposición 16 | correcta |
| Párrafo «Computer check» | exacto; lo reproduje |

**Teorema A, comprobado a mano:**
- χ está bien definido: siempre se aplica exactamente uno de los cuatro casos.
- Paso 2:
  - no hay picos si i=0 ni valles si i=1;
  - H₁ es un segmento final para ≺ y en él ≺ coincide con el orden lex; en H₀ es el opuesto;
  - c = i en (inc) y c = 1−i en (dec).
- Claim 3(a):
  - en los subcasos j=1 y j=0, e₁, e₂ y el sentido del in-order son correctos;
  - (b) vale mediante m = s↾d, con s <_in m <_in s′;
  - de ahí se sigue que nodos distintos de T tienen longitudes distintas, lo cual es coherente.
- Pasos 4 y 5:
  - los tres casos de φ funcionan en (inc) y en (dec);
  - el mínimo, el máximo, el sucesor y el predecesor existen;
  - x ↦ x∧x⁺ es inyectiva.
- Paso 6: los cuatro casos de signo son correctos.

No encontré ningún conjunto homogéneo sin tratar.

**Comprobaciones por ordenador.** Son análogos finitos: cadenas de longitud n, un ≺ aleatorio y una ψ inyectiva aleatoria.
- Mi script independiente, `sources/review3/check_theorem_a.py`:
  - exhaustivo, con todos los conjuntos homogéneos (0 fallos en todos los casos):

    | n | pruebas | conjuntos |
    |---|---|---|
    | 3 | 300 | 23 009 |
    | 4 | 200 | 245 737 |
    | 5 | 72 | 1 961 714 |
    | 6 | 2 | 1 766 139 |

  - voraz: 9 000, 3 600 y 1 500 conjuntos para n = 6, 7 y 8 (hasta |H| = 14), sin fallos;
  - control de sensibilidad: tres mutantes del coloreado fallan en 36 536 de 72 463, 15 234 de 72 470 y 20 960 de 76 452 conjuntos (n=4), así que la prueba detecta errores.
- El script del proyecto, `checks/theorem_a_finite.py`:
  - modo normal: 11 600 conjuntos sin fallos;
  - `--exhaustive`: 18 480 192 conjuntos para n=3 sin fallos (4 min 51 s);
  - ambas cifras coinciden con proof.md:361.
- Límite: en lo finito el buen orden es trivial. Los pasos que solo existen en el caso infinito (mínimo y máximo, sucesor y predecesor, |T| ≥ κᵢ) los comprobé a mano.

**Teorema 9, paso 11:**
- L¹ = 2^{<κ} y L² = κ son correctos.
- La condición (12) se cumple con exponente 4 para todo κ singular.
- (C14)(v) cubre γ ≥ 3 e (i) cubre n ≥ 5.
- (ii) y (iii) no se aplican, porque 2^{<κ} > κ y κ es singular.
- (iv) solo vale para exponente 3.

Por tanto, tras el paso 8, el residuo es exactamente (★★).

### 2. Hallazgos

**MAJOR:** ninguno.

**M1 (MINOR). La región nueva es más pequeña de lo que dicen varios estados.**
- Dónde:
  - proof.md:418 (Teorema C);
  - proof.md:958–959 (Corolario F);
  - filas de la tabla en proof.md:1065 y 1071–1072.
- Por qué. Si 2^λ ≤ 2^{2^ν} para algún ν < κ, (i) y (ii) ya son clásicos:
  - 2^{2^ν} ↛ (ν⁺,ν⁺)³ y 2^{2^ν} ↛ (ν⁺,5)⁴ salen de (19.14)/(C1) más el Lema 24.1 a)/(C6);
  - es justo el paso 9 del Teorema 9.
- Esto también ocurre con 2^{<κ} no alcanzado: con Easton es consistente que 2^{<κ} no se alcance y que 2^{2^{<κ}} = 2^{2^ℵ₀}.
- Por tanto, la región nueva es λ = 2^{<κ} > κ con 2^{2^ν} < 2^{2^{<κ}} para todo ν < κ, que son las hipótesis de los Problemas 40.4/40.6. Decir solo «2^{<κ} no alcanzado» no basta.
- Además:
  - la fila de r=3 marca como nueva toda la fila, pero los pasos 9–11 resuelven, sin mirar cf κ, todo salvo el caso γ=2 con objetivo finito 4;
  - «(a) is new» incluye λ ≤ κ y λ ≤ 2^ν, que el propio estado del Teorema C da como conocidos.
- Arreglo: en esos cuatro sitios, escribir «nuevo solo si λ = 2^{<κ} > κ y 2^{2^ν} < 2^{2^{<κ}} para todo ν < κ (para r=3, además γ=2 y objetivo finito 4); el resto es conocido».

**M2 (MINOR). Falta el antecedente más cercano: EHMR84 Cor. 25.9, p. 145.**
- Lo verifiqué en imagen: *«Let κ≥ω and 2^ρ≥cf(κ), and assume that 2^σ<2^{<κ} for any cardinal σ<κ. Then 2^{2^{<κ}} ↛ (κ,κ,(4)_ρ)³»*.
- Debajo, el libro dice que el Lema 24.1 *«is not applicable here, and fails to confirm the expected relation»* para ℵ_{ω₁}. Es justo el hueco que cubre el Teorema A.
- No afecta a la novedad, porque D usa dos colores frente a 2+ρ, y el libro da (7) como abierto en la p. 245.
- Arreglo: añadir esta cita a «What EHMR84 has for the new case» (proof.md:423) y a RESEARCH.md §2.

**M3 (MINOR). El Lema 11A dice «classical» sin fuente** (proof.md:806), en contra de la norma del propio documento.
- Fuente exacta: EHMR84 Cor. 17.6, relación (24), p. 98.
  - Tomando λ=3, ρ=κ, τ₁=γ y τ₂=0 se obtiene (2^{<κ})⁺ → (κ)²_γ.
  - La tilde del libro indica potencia débil, como confirma Cor. 25.4 (ii).
- También vale Hajnal–Larson, *Partition Relations* (2010), Teorema 2.9 con r=2.
- Arreglo: estado «Known» con estas citas.

**NIT:**
- **N1**, proof.md:139: la prueba (ii)⇒(iii) del Thm 29.6 está en las pp. 174–175, no en la 173. Además, el libro imprime «(vi)» donde debería decir (iv).
- **N2**, línea 147: el libro dice «any of the conditions», no «any one of».
- **N3**, línea 126: (C13) no se usa como paso de prueba. El Teorema C(ii) reprueba el caso (3), y (4) solo aparece en el estado del Teorema 6.
- **N4**, proof.md:481: cita el Lema B(a), que es para θ regular, y la frase es circular. Arreglo: «bajo (C17), 2^{<κ}→(κ)²₂; por el Lema 19.4 no existe el orden que necesita el Teorema A».
- **N5**, líneas 128 y 708: en (C14), κ es la base; en el paso 11, κ es el objetivo y K la base. Añadir «la κ del libro es nuestra K».
- **N6**, líneas 333–334: cambiar «contradicts x <_lex y» por «x <_lex y <_lex x⁺, en contra de la elección de x⁺».

### 3. Citas verificadas en imagen

| Cita | Página | Resultado |
|---|---|---|
| (C13) Thm 25.1 | 138 | coincide, literal |
| (C14) Lemma 40.5; hipótesis (1); L₃ y Lⁱ | 249; 244; 234 | coincide |
| (C15) Thm 29.6 | 172 | contenido correcto; página de la prueba y «(vi)», ver N1 |
| (C16) Cor 21.3 | 115 | coincide |
| (C17) Shelah | 117 (Cor 27.4 en la p. 161) | coincide |
| (C10) Cor 25.7 | 144 | coincide |
| Cor 25.4 | 141 | contenido correcto; ver N2 |
| Cor 25.5 | 141 | coincide |
| Def 19.5 y Lemma 19.4; (19.14); Cor 19.8 (15) | 106–109 | coincide |
| Thm 21.1 y Cor 21.4–21.6 | 114–117 | coincide |
| Lemma 24.1 | 132 | coincide con el uso que se le da |
| Lemma 39.3, casos 1 y 2; Lemma 40.2 | 242–244 | coincide |
| Problema 40.4 | 245 | coincide |
| p. 246: relación (8), «essential difference», Lemma 40.3 (ix) c* | 246 | coincide (el libro tiene una errata: ℵ₁ por ℵ_{ω₁}) |
| Problema 40.6 y lista del Lemma 40.5 | 251 | coincide |
| Lemma 40.7 | 251–252 | coincide |
| Thm 41.1, Excepciones 1 y 2 | 253–256 | coincide |

**No verificado:** la nota sobre el #1219 en las líneas 776–779 («the community database lists it as proved, with a Lean proof») y la afirmación de README sobre DotCSV. erdosproblems.com pide a los agentes de IA que no la lean.

### 4. Novedad

No he encontrado ninguna fuente anterior que contenga el Teorema A, el Teorema C en su región nueva ni el Corolario D. La afirmación de novedad se sostiene si se corrige M1 y se añade la cita de M2.

**Antecedentes más cercanos** (ninguno contiene estos resultados):
- **EHMR84:**
  - Lema 24.1 (p. 132): para superíndice 3 necesita un objetivo regular, o bien añadir colores, como en (5).
  - Cor. 25.9 y Thm 25.6: usan colores extra.
  - Lemma 40.3 (ix) c* y Lemma 40.7: un tercer color o una base menor (potencia débil).
  - §37 (pp. 229–232): su relación «S-arrow» es exactamente la hipótesis del Teorema A, pero solo trata superíndice 2.
  - §§51–53: relaciones con corchetes; no hay nada para 2^λ con superíndice 3.
- **Erdős–Rado 1956, Lema 4:** colorea por permutaciones con la misma base y colores extra; no hay salto a 2^λ.
- **A. L. Jones 2000:** trata tipos de orden; es otro enunciado.
- **Hajnal–Larson 2010, Teorema 2.11:** necesita un objetivo regular.
- **Eisworth y Garti–Hayut–Shelah:** tratan sucesores de singulares, con corchetes o con pares.
- **Repositorio de GitHub 1337isnot1337 (issues #1091, #1146 y #1153):** resultados de «paletas» sobre el #1167; nada sobre conjuntos ordenados ni sobre los problemas 40.4/40.6.

**Búsquedas realizadas:**
- **EHMR84 en imagen:** §§16–17, 19, 21, 23–25, 29, 37, 38–41 y 51–53. El OCR completo lo usé solo para orientarme.
- **Otros textos locales:** Hajnal–Larson y el resumen de Komjáth 2025, que es de pago.
- **Web:** 7 búsquedas (4 extendidas y 3 estándar) sobre:
  - el stepping-up negativo con conjuntos ordenados o cardinales singulares;
  - «Problem 40.4/40.6»;
  - particiones de Sierpiński;
  - «established by an ordered set»;
  - 2^{2^{<κ}} con (κ,κ)³.
- **Leídos:** las transparencias y la tesis de máster de de Graaf (2021), Beers (2019) y el repositorio de GitHub.

**Límites:** no leí Komjáth 2025 completo, ni los libros de Todorcevic, ni revisé a fondo los artículos de Shelah. Tampoco revisé por mi cuenta EHR65 ni ErHa71; EHMR84, que es de 1984, sigue dando (7) y (17) como abiertos.

No he editado nada del repositorio (`git status` limpio). Mis archivos auxiliares están en `sources/review3/`, que git ignora: scripts, registros e imágenes de páginas.

Fuentes web consultadas:
- [Eisworth, arXiv 0912.5366](https://arxiv.org/pdf/0912.5366)
- [Eisworth, arXiv math/0703647](https://arxiv.org/abs/math/0703647)
- [Eisworth, arXiv 1001.0194](https://ar5iv.labs.arxiv.org/html/1001.0194)
- [Garti–Hayut–Shelah, arXiv 2502.16625](https://arxiv.org/pdf/2502.16625)
- [Beers, arXiv 1904.07790](https://arxiv.org/pdf/1904.07790)
- [Transparencias de de Graaf (Hamburgo, 2021)](https://www.math.uni-hamburg.de/spag/ml/MLSeminar/Slides/20210527_deGraaf.pdf)
- [Tesis de máster de de Graaf (ILLC, 2021)](https://eprints.illc.uva.nl/id/eprint/1797/1/MoL-2021-07.text.pdf)
- [GitHub, issue #1153](https://github.com/1337isnot1337/solved-conjectures/issues/1153)
- [GitHub, issue #1146](https://github.com/1337isnot1337/solved-conjectures/issues/1146)
