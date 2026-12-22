# Independent review 1 (verbatim)

(`proof.md` here is the file that has been called `zfc-results.md` since 2026-12-22.)

Referee: a separate Claude Opus 5.5 instance, given only the text of `proof.md` and the local
scans of EHR65 and ErHa71. It reviewed the first version of `proof.md` (commit `13c995c`),
which used an older numbering. The report is reproduced verbatim, in Spanish, as written,
except that local absolute paths have been shortened to paths relative to the repository.

Old → new numbering: Theorem 4 → Theorem 5; Theorem 5 → Theorem 6; Lemma 6 → Lemma 8;
Theorem 7 → Theorem 9; Lemma 8 → Lemma 11; Theorem 9 → Theorem 12; Theorem 10 → Theorem 13;
Prop. 11 → Prop. 15; Prop. 12 → Prop. 16(a). (C4)(1)–(5) are now (C4) e), a), b), c), d).

How each point was addressed: see `RESEARCH.md` §5.1. In short, MAJOR 1 was resolved by
quoting EHMR84 Lemma 24.1 from the scan (p. 132) and by an independent proof (Prop. 7).

---

**Conclusión.** No he encontrado ningún resultado falso. Las demostraciones propias de `proof.md` se sostienen en ZFC tal como están escritas. El único problema serio es de cita: el Teorema 7 y una fila de la tabla dependen de (C4)(4), que no está en EHR65 y solo se cita a través de un resumen web. Lo demás son fallos menores en enunciados, tabla y notación. He contrastado las citas con EHR65 pp. 115–129 y ErHa71 p. 20 (en `sources/img/`). No he consultado EHMR84 ni la web.

## Hallazgos

**MAJOR 1 — (C4), §0; se usa en el Teorema 7, paso 2, y en la tabla del §5.**
- **Falta referencia precisa.** (C4) lleva la etiqueta [citado], pero su fuente es «EHMR84 resumido en erdosproblems.com», sin número de teorema. Incumple la propia definición de [citado].
- **Lo que sí está en EHR65 y se puede citar así:**
  - (C4)(2) es el Lema 5A (p. 125).
  - (C4)(3) es el Lema 5B.
  - (C4)(5) es el Lema 5C.
  - (C4)(1) se deduce: Ramsey si γ es finito; Lema 2 + (C7) si γ es infinito y r ≥ 3. Para r = 2, véase MINOR 4.
- **(C4)(4) no está en EHR65.** Dice «r ≥ 3, κ_0 y κ_1 infinitos», con el resto arbitrario. Lo único parecido es el Corolario del Lema 5D′ (p. 127), que exige a, b_0, …, b̂_m ≥ ℵ_0, es decir, ningún objetivo finito. ErHa71 p. 20 solo atribuye a 5A/5F casos como «two of the b_ν infinite and one regular».
- **Lo que cubren las herramientas del propio texto:**
  - F infinito: paso (d), que no mira los objetivos infinitos.
  - F = ∅: Corolario de 5D′.
  - Algún objetivo infinito regular: (C4)(3).
  - λ ≤ 2^ν con ν por debajo de un objetivo infinito: recoloreado de (e1).
  - λ igual a un objetivo infinito: Teorema 5.
- **Lo que depende solo de (C4)(4):** r = 3, al menos dos objetivos infinitos todos singulares, 1 ≤ |F| < ω y λ grande. Ejemplo bajo GCH: objetivos ℵ_ω, ℵ_{ω·2}, 4 y λ = ℵ_{ω·2+1}.
- **Consecuencia:** mientras no aparezca el teorema exacto de EHMR84, no están demostrados el conjunto de excepciones (★) ni la fila «r = 3, ≥ 2 infinite targets: EHMR84».

**MINOR 2 — Teorema 10: el «In particular» (κ límite fuerte) y la observación «Under GCH, cases 1–4 cover cf κ ≤ μ⁺».**
- El caso 4 exige ν^μ < κ para todo ν < κ. Con ν = 2 da 2^μ < κ, luego μ < κ.
- Si μ ≥ κ, ningún caso de 1–4 se aplica tal como están enunciados.
- La afirmación es cierta de todos modos. Si λ > 2^μ, Erdős–Rado (2^μ)⁺ → (μ⁺)²_μ da un conjunto α_0-homogéneo de tamaño μ⁺ ≥ κ, y la hipótesis de NSU falla. Si λ ≤ 2^μ, vale el caso 3.
- Arreglo: añadir esa línea, que vale siempre que κ ≤ μ⁺.

**MINOR 3 — El Teorema 10 frente a la tabla.**
- El Teorema 9 más el recoloreado resuelven «μ infinito, cf κ ≤ 2^μ, λ = κ» sin necesitar ν^μ < κ. El Teorema 10 no enuncia ese caso y ninguna fila de la tabla lo recoge.
- La fila «σ(κ,μ) > κ, λ > κ: open» debería decir: cf κ ≤ 2^μ y max(κ, 2^μ) < λ ≤ σ(κ,μ).
  - λ ≤ 2^μ es el caso 3.
  - λ > σ lo excluye el Lema 8, aplicable porque Erdős–Rado da κ > μ⁺.

**MINOR 4 — Filas de la tabla que faltan o exageran.**
- **(a) Falta «r = 2 sin objetivos infinitos», y está resuelto.**
  - Con γ finito, Ramsey.
  - Con γ infinito, Erdős–Rado da λ ≤ 2^{|γ|}. El colorante del caso 3 del Teorema 10, 2^λ ↛ (4)³_{2×|γ|}, se recolorea sobre γ.
- **(b) La fila «r = 2, ≥ 2 infinite targets, all singular: open» exagera.** El colorante del caso 3 no usa los colores infinitos, así que ese caso queda resuelto cuando |F| es infinito y λ ≤ 2^{|F|}.

**MINOR 5 — Las etiquetas «(new)» no están justificadas.**
- El Teorema 7(d) es el Lema 5D de EHR65 más Hilbert hotel.
- El Teorema 4 es el Lema 5E más Ramsey/EDM.
- Los colores extra de 5D/5E están pensados justamente para esto, y ErHa71 p. 20 ya da por cubiertos los casos regulares. Sin revisar EHMR84 no se puede afirmar novedad.

**MINOR 6 — Teorema 10, caso 4: «κ > μ holds because κ ≤ λ and, by Erdős–Rado…».**
- «κ ≤ λ» no interviene; la hipótesis con ν = 2 ya da κ > 2^μ.
- Erdős–Rado se usa aquí y en las Observaciones, pero no figura entre (C1)–(C8).

**MINOR 7 — Observación sobre (★).**
- «NSU holds vacuously if Hajnal-type conjectures hold» requiere 2^{<κ} → (κ, n_1, …, n_k)³ para todo k finito y todo n_i ≥ 4. Eso es estrictamente más fuerte que la forma citada, con k = 1 y n_1 = 4.
- La atribución a #1219 y a Komjáth 2025 no se puede comprobar con las fuentes dadas.

**MINOR 8 — Teorema 4, paso 3.** Supone «κ_{α_0} regular» pero no lo usa, y el caso 1 del Teorema 10 lo reutiliza para κ singular. Conviene enunciarlo para cualquier κ_{α_0} infinito.

**MINOR 9 — Choques de notación.**
- λ es el cardinal de NSU y también la función de bloques λ(ν) en los Teoremas 5 y 9.
- κ_i (bloques) choca con κ_α (objetivos) en el Teorema 7(e2).
- F es el conjunto de colores finitos y también el colorante del Teorema 9, paso 3.
- b(x,y) choca con los b_ν de EHR.

**Detalles menores.**
- Prop. 11, parte 1: en «≤ θ + |B_j|», j tiene que ser el último bloque que toca el conjunto; si no hay último, la cota es θ.
- Prop. 11, parte 2: la suma correcta es |Y| = Σ_j |B_j ∖ {c_j}|.
- (C8): el «by transitivity» presupone |X| ≥ s.
- Teorema 5, caso 2: es más enrevesado de lo necesario. Basta el argumento (17) de EHR: aplicar (★) dos veces da b ≤ ρ en una cola. Después se restringe a ⋃_{i≤ρ} C_i, de tamaño ≤ κ_ρ, y se aplica el Lema 3.

## Comprobado y correcto

- **Citas a EHR65.** (C1) y (C5)–(C8) coinciden con EHR65 pp. 118–127, incluido el desfase de exponente.
- **Hipótesis de 5B/5E.** La lectura «b = b′ ⇒ infinito y regular» es la correcta: 13.7 exige |X| ≥ ℵ_0 y 13.8 exige b = b′.
- **13.7 con b singular.** Vale, porque su argumento de cola solo usa que las colas de ω(b) tienen tamaño b. También he verificado 13.6(a)(ii) para r = 4.
- **Fact L, Lema 3 y Lema 2.** σ es inyectiva y n_{α_i} ≤ n_{α_{i+c}}.
- **Teorema 5.** Revisados el paso por 13.6, (★), el caso 1 (c: κ → θ estrictamente creciente), el caso 2 (ρ*, ξ_1, cola dentro de un solo bloque) y la cota por el Lema 3. Es válido en ZFC e implica el Teorema 13 de EHR sin GCH.
- **Lemas 6 y 8.** Revisados (T1)–(T5), la unicidad por (predecesores, tipo), |L_ξ| ≤ max(|ξ|, μ)^μ y κ ≤ σ(κ,μ).
- **Teorema 9.**
  - Los bloques particionan κ con |C_i| = κ_i.
  - En las ternas del mismo bloque, todos los δ caen en un único C_i.
  - Los pares de δ de las cuatro ternas son correctos para t = 0 y t = 1.
  - h no tiene triángulos.
- **Recoloreados.** Todos respetan los objetivos: 5 ≤ n_β + 1 con n_β ≥ 4 (r = 3) y 4 ≤ n_β + 1 con n_β ≥ 3 (r = 2).
- **Aritmética cardinal.** El paso de Hausdorff es correcto, y σ(ℵ_ω, ℵ_0) = 2^{ℵ_0} cuando 2^{ℵ_0} > ℵ_ω.
- **Prop. 12.** Coincide con el Problema 1 de ErHa71 y con el (∗)Teorema 10 de EHR65 (a = ℵ_ω).
- **(★).** Dado el paso 2, es exactamente lo que no cubren (d), (e1) y (e2).

## Veredictos

| Enunciado | Veredicto |
|---|---|
| Prop. 1 | Correcta |
| Lema 2 | Correcto |
| Lema 3 | Correcto |
| Teorema 4 | Correcto (citar (C4)(2) como EHR65 Lema 5A) |
| Teorema 5 | Correcto (ZFC) |
| Lema 6 | Correcto |
| Teorema 7 | Laguna: los pasos propios son correctos, pero «≥ 2 objetivos infinitos singulares, F finito no vacío» depende de (C4)(4), sin verificar |
| Lema 8 | Correcto |
| Teorema 9 | Correcto |
| Teorema 10 | Correcto con arreglos menores (μ ≥ κ en «In particular» y en la observación GCH; añadir el caso λ = κ) |
| Prop. 11 | Correcta (detalles menores) |
| Prop. 12 | Correcta |
| Tabla del §5 | Hay que revisarla (MAJOR 1, MINOR 3–5) |