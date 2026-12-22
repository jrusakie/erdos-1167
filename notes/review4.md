# Review 4 (independent, hostile referee, forcing) — verbatim

Delegated review (Claude Opus 5.6, maximum effort), 2026-12-22. The reviewer received only `counterexample.md` (as of
commit `859626a`), the sources and a task description, and was told to try to break the proof. The report is reproduced
below as written, in Spanish; only local absolute paths have been shortened. Line numbers refer to that version of
`counterexample.md`. All findings, and the three remarks on the corrected copy, were applied afterwards (RESEARCH.md §5).
The script that the reviewer mentions is in `checks/review4/`.

---

# Informe de arbitraje: «The negative stepping-up lemma for pairs can fail»

Texto revisado: `counterexample.md` (424 líneas). Fecha: 22 de diciembre de 2026.

## Veredicto

**La prueba es correcta.** He intentado romperla línea a línea y no he encontrado ningún error mayor: el Teorema 1 se
sigue de los hechos citados y el Corolario 2 se sigue del Teorema 1.

Hay un error menor que conviene corregir antes de publicar: el hecho citado (F7.2) es falso tal como está escrito. El
único caso que la prueba necesita sí es verdadero, así que se arregla con un párrafo. Hay además tres detalles de
redacción.

El alcance está bien descrito en el texto. Es un resultado de consistencia relativo a un supercompacto: si ese cardinal es
consistente, ZFC no demuestra (NSU) para `r = 2`. No refuta (NSU) en ZFC, no prueba que (NSU) sea consistente y no dice
nada bajo GCH.

## Hallazgos

### MAYOR

Ninguno.

### MENOR

**M1. (F7.2) es falso para el forcing tal como lo define el texto** (§1, línea 61; se usa en la línea 112, al final del
Lema 2.5).

*Por qué falla.* Sean `β = c_{ω·2}` y `p = ⟨⟨β, β∖(2^χ+1)⟩, ⟨λ, λ∖(β+1)⟩⟩`. Se tiene `o(β) = o(c_ω) = 1`, `p` es una
condición, `κ(p) = {β} ⊆ C` y `C∖κ(p) ⊆ B(p)`. Pero `p ∉ G`: por debajo de `β` solo se pueden insertar ordinales de orden
menor que 1, así que `p` fuerza que `C∩β` tiene tipo `ω`, y en realidad tiene tipo `ω·2`. Benhamou y Gitik enuncian la
igualdad (Prop. 1.4, p. 9) después de restringirse a un conjunto denso de condiciones (pp. 7–8), en las que `B(t_k)` solo
contiene ordinales de orden menor que `o(κ(t_k))`. El texto omite esa restricción.

*Por qué no afecta al resultado.* (2.3) solo usa la implicación que parte de `p ∈ G`, que es cierta. El Lema 2.5 usa la
recíproca solo para el último conjunto de la condición, y ahí el obstáculo no existe, porque todos los elementos de `C`
tienen orden menor que `χ = o(λ)`.

*Corrección.* Sustituir el punto 2 de (F7) por lo siguiente, y citar 2a en (2.3) y 2b en la línea 112:

> 2a. If `p ∈ G`, then `κ(p) ⊆ C` and `C∖κ(p) ⊆ B(p)`.
>
> 2b. If `q⌢⟨λ,A⟩ ∈ G`, `α` is the last ordinal of `q`, `B ∈ 𝓕` and `C∖(α+1) ⊆ B`, then `q⌢⟨λ,B∖(α+1)⟩ ∈ G`.
>
> *Proof of 2b.* If `β ∈ C∖(α+1)` and `o(β) > 0`, then `B∩β ∈ 𝓕_β`: otherwise `β∖B ∈ U(β,i)` for some `i < o(β)`, and by
> coherence and density some element of `C∩(α,β)` lies outside `B`. Now let `r ∈ G`, `r ≤ q⌢⟨λ,A⟩`, say
> `r = q'⌢⟨s_1,…,s_m⟩⌢⟨λ,A'⟩` with `q'` below `q` and top `α`. Intersect the sets of `s_1,…,s_m` and `A'` with `B`. This
> gives a common extension of `r` and `q⌢⟨λ,B∖(α+1)⟩`, because `κ(s_j) ∈ C∖(α+1) ⊆ B` and `o(κ(s_j)) < χ = o(λ)`. So
> `q⌢⟨λ,B∖(α+1)⟩` is compatible with every element of `G`, hence it is in `G`. ∎

### DETALLE

**D1. Falta «no numerable» (o «singular») en la elección de `μ`** (§2.2, línea 78). El propio `ω` es límite fuerte de
cofinalidad `ω`, y si en `V` vale CH cumple `2^ω = ω^+`. Con `μ = ω` quedaría `χ = ω_1`, (F5) no se aplicaría y
`(2^ω)^+ < χ` sería falso. Basta escribir «an uncountable strong limit cardinal `μ < λ`»; `ℶ_ω(λ)` lo es y la reflexión
funciona igual.

**D2. (F6) no lleva localizador** (§1, línea 49). El enunciado es correcto: lo he comprobado reconstruyendo una prueba
(apéndice). Conviene dar una referencia precisa o incluirla.

**D3. «not even for `r = 2`»** (§0, línea 27) sugiere que `r = 2` es el caso fácil, y es el difícil. Para `r ≥ 4` con `κ_0`
infinito y parámetros no degenerados, (NSU) es un teorema (EHMR84, Lema 24.1(d), p. 132, donde el exponente es
`r+1 ≥ 5`). Propuesta: «ZFC does not prove (NSU) for `r = 2`».

### Nota sobre la copia ya corregida

Mientras terminaba este informe, el `counterexample.md` de la raíz del repositorio ya se estaba corrigiendo. He comparado
con el texto revisado la versión de las 01:48 del 22 de diciembre (sha256 `acd6c137…`). M1, D1, D2 y D3 están bien
resueltos. También son correctos la prueba nueva de (F6), la convención añadida en 3.2 y la retirada de la hipótesis
sobrante de 4.4(b). Quedan tres retoques de redacción en lo añadido:

- **Líneas 30–31.** «So ZFC does not prove that the condition can be replaced» necesita la misma salvedad que la línea 27:
  solo si «ZFC + there is a supercompact cardinal» es consistente.
- **Línea 33.** «(NSU) holds for all parameters if `V = L`» es falso leído con la definición de la línea 14, que admite
  parámetros degenerados: con `γ = 1`, `κ_0 = λ^+` y suma cardinal, la hipótesis de (NSU) es trivial y la conclusión es
  falsa. `positive.md` los excluye. Aquí hay que decirlo también: «for all parameters with `γ ≥ 2` and all `κ_α > r`».
- **(F6)(ii), línea 58.** «for all `α ∈ A_j` and `i' < i < j`» deja fuera `i = 0` en la primera condición. Basta escribir
  «for all `α ∈ A_j` and `i < j`: `f^j_i(α)` is …; and, for all `i' < i`, the function …».

## Respuestas a las preguntas del encargo

**Orden de las extensiones y absolutez.** Correcto en cada uso.

- En `V_0` están `κ`, los `ν_k`, los marcos `𝔛_k`, los conjuntos `X_k` y las sucesiones `⟨r_w⟩` del Lema 3.4.
- En `V` están las funciones `F_k`, los ultrafiltros `𝓤^k_y`, los nombres `τ_α`, los conjuntos `B_α(τ)`, los `s_j`, los
  `H(j,ζ)` y `𝓑`.
- En `W` se evalúan `c`, `E(z;y)`, `a(y)` y `H`; `E(z;y)` y `a(y)` resultan ser elementos de `V`.
- Los dos cruces delicados están bien. Todo `Z ⊆ X` de `V` con `|Z| < λ` está en `V_0`, porque `P` no añade sucesiones de
  longitud `< λ`. Y `F_k ∈ V` entra en el Lema 3.3 a través de un nombre que sí está en `V_0`.

**`𝕄_α`, `G_α`, top, índice, (2.2) y (2.3).** Correctos. El índice es el tipo de orden de `C∩α`, que la condición decide.

**Lema 2.5.** Correcto, con la corrección M1. Que `|S| > α` no importa: basta que haya menos de `λ` sentencias, porque la
condición que se reduce es `⟨⟨λ,A⟩⟩` y `𝓕` es `λ`-completo. Si `α` es punto límite de `C`, el par `⟨α,B(t_n)⟩` forma parte
de `q ∈ 𝕄_α` y la factorización es la misma.

**`E(z;y)` y `a(y)`.** Están en `V`: una función de `χ` en `R×R` se codifica con un subconjunto de `χ`, y
`P(χ)^W = P(χ)^V`. Como `R` y `(R×R)^χ` tienen tamaño `2^χ < λ`, el Lema 2.5 las decide puramente.

**Conjuntos «safe».** No se usa ninguno sin haberlo hecho seguro. Además de leerlo, lo he comprobado con
`check_inference.py`, que solo admite los conjuntos que el texto declara en cada paso. En 6.1 cada conjunto declarado es
necesario y no falta ninguno.

**La intersección diagonal `𝓑`.** Es legítima. Para cada `ζ ∈ Ω`, `⋂_{j<χ} 𝓑(j,ζ)` está en `U(λ,i)` para todo `i < χ`, y
cada `U(λ,i)` es normal y contiene el club `K`.

**(6.5)–(6.7).** Se cumplen. Como `C∖(α+1) ⊆ 𝓑 ⊆ K`, se tiene `ρ_{α_j} = α_j`. Por eso `Z(j,α_j)` contiene los `s_i`
(`i ≠ j`) y los `H_i` (`i < j`), y `𝓑(j,α_j)` es seguro por encima de `α_j`.

**Tamaño y tipo de orden.** Cada `H_j` tiene tipo `α_j` y los `H_j` son bloques sucesivos por debajo de `y`. La suma
ordinal `Σ_{j<χ} α_j` es `λ`, porque los `α_j` son cofinales en `λ` y `χ = cf λ`. Luego `H ∪ {y}` tiene tipo `λ+1` en `W`.

## Cardinalidad

- `κ = 2^{ℶ_19(λ)}` en `V_0`, luego `κ^λ = κ` y `2^λ = κ` en `V`.
- `|𝕄| ≤ κ` y `𝕄` tiene la condición de cadena `λ^+`; por tanto `(2^λ)^W ≤ κ^λ = κ` y `κ` sigue siendo cardinal en `W`.
- En el Lema 3.3, Erdős–Rado se usa en `V_0`, con exponente 6 y con `ν` igual a `ℶ_11(λ)`, `ℶ_6(λ)` y `2^λ`. Hay a lo sumo
  `2^λ ≤ ν` colores `Θ`, y lo máximo que se necesita es `ℶ_16(λ)^+ ≤ κ`. Correcto. En 6.1 se usa además
  `(2^ω)^+ → (3)²_ω` en `V`, también correcto.
- `μ` existe por reflexión, con la salvedad D1, y `χ = μ^+ = 2^μ < λ`.
- `χ ↛ (χ,(3)_ω)²` pasa de `V` a `W` porque `P(χ)` no cambia, y de ahí sale `λ ↛ (λ,(3)_ω)²` como dice 2.6.

## ¿Demuestra demasiado?

No. En los seis enunciados probados, el argumento se detiene en un paso identificable.

| Enunciado cierto en ZFC | Paso donde el argumento deja de aplicarse |
|---|---|
| `2^λ ↛ (λ^+,4)³` (EHMR84, 25.2) | 6.3–6.4. La tipicidad y la seguridad solo alcanzan a menos de `λ` puntos a la vez, y `H` es unión de `χ` piezas de tamaño `< λ`. |
| `2^λ ↛ (λ,(4)_ρ)³` si `2^ρ ≥ cf λ` (25.7) | 6.1. Hacen falta `(2^ρ)^+` niveles `b(ξ)` por debajo de `χ`, y no los hay si `χ ≤ 2^ρ`. |
| `2^λ ↛ (λ,ω,(4)_ω)³` si `λ` es singular límite fuerte y `λ ↛ (λ,(3)_ω)²` | 6.1, caso `ε' ≠ 0`. La sucesión `y > y_2 > y_1 > …` es descendente y solo da conjuntos finitos. |
| `2^λ ↛ (λ,λ,(4)_ω)³` si `λ ↛ (λ,(3)_ω)²` (24.1(5)) | El mismo paso que en la fila anterior. |
| `λ ↛ (λ,4)³` para `λ` singular (25.3) | 5.1. El dominio debe tener al menos `ℶ_16(λ)^+` puntos (calculado en `V_0`). |
| (NSU) con exponente `r+1 ≥ 5` (24.1(d)) | 6.4. Con 4 o más puntos hay conjuntos con dos puntos en cada uno de dos cúmulos, y su color puede depender de `(v_i,v_j)`. El texto solo controla cada `v_j` por separado; con ternas basta. |

**Coloraciones concretas.** Para `x ≠ y` en `^λ2` sea `v(x,y)` el menor `v` con `δ(x,y) < c_v`, y sea `e` un testigo de
`χ ↛ (χ,(3)_ω)²`. Si los tres valores de `v` en una terna no coinciden, hay un punto solitario `z` y una pareja `{x,x'}`
con `b = v(z,x) = v(z,x') < v = v(x,x')`.

- *Coloración natural:* 0 si los tres valores coinciden o si `e(b,v) = 0`; en otro caso, el par formado por `e(b,v)` y el
  lado lexicográfico de `z`. No tiene 4-conjuntos homogéneos de color distinto de 0. El `H` del texto es 0-homogéneo y no
  contradice la elección de `e`: solo usa un nivel de ramificación `b` y niveles `v_j` con `e(b,v_j) = 0`, y ninguna terna
  ve dos niveles `v_i`, `v_j` a la vez.
- *Coloración de la tercera fila:* igual, pero cuando `e(b,v) = 0` se da color 0 si `z` precede a `x` y `x'` en el buen
  orden, y color 1 si no. Con ella `(a*^<_b(v), a*^>_b(v)) = (0,1)` para `v > b` con `e(b,v) = 0`. Entonces todo `T_b` está
  acotado, y 6.1 solo produce conjuntos finitos de color 1, que no son contradictorios.

**Literatura.** No hay conflicto con EHMR84. El Corolario 25.5 (p. 141, `↛ (κ,4,4)³`) parece contradecir (b), pero su
exponente es la potencia débil `2^{<κ}`, que para `λ` límite fuerte es `λ`. La observación de la p. 144 deja abierto si
`2^ρ ≥ cf κ` puede sustituirse por `cf κ ↛ (cf κ,(3)_ρ)²` cuando `κ` es singular; el Teorema 1 da una respuesta negativa
consistente para `ρ = ω`.

## Intentos de contraejemplo a los lemas

- **2.5.** Nombres que dependen de infinitos puntos posteriores de `C`, como `v ↦ f(c_v)` con `f : λ → 2`, también con `α`
  límite. Cada `U(λ,i)` fija el valor de `f` en los puntos de orden `i`, así que un solo `B` decide la función entera.
- **3.3.** Valores como `g_{max(x,y)}`, `g_x + g_y`, un bit independiente por terna, y soportes que tocan otros elementos de
  `X` (por ejemplo `x+1`). La homogeneidad de `Θ` elimina este último caso. He rehecho las afirmaciones A y B y la buena
  definición de `π*`.
- **4.2 y 4.4.** Bits independientes por terna: el límite se alcanza por genericidad (Lema 3.4) también en el marco más
  fino. La hipótesis de 4.4(b) «every element of `X*` is a limit point of `𝔛`» no se usa; es inofensiva.
- **5.4.** Cada cláusula sale de donde dice el texto, para `k = 0, 1, 2`.
- **6.1.** Si `T_b` está acotado para `b` cofinales, Erdős–Rado da tres niveles homogéneos y el 4-conjunto aparece. Los dos
  casos están comprobados también con el programa.
- **6.4.** El programa confirma que todas las ternas de `H ∪ {y}` valen 0 (6 cúmulos de 5 puntos más `y`, 4495 ternas).

Ningún intento ha dado un contraejemplo.

## Corolario 2 y alcance

El Corolario 2 se sigue del Teorema 1, tanto si `+1` es suma cardinal como si es ordinal: `λ ↛ (λ,(3)_ω)²` y
`2^λ → (λ+1,(4)_ω)³` valen en el mismo modelo `W`. Los parámetros no son degenerados, y corresponden al caso que la
literatura señala como difícil: un `κ_α` singular y los demás finitos.

El texto no exagera, salvo el matiz D3. Por sí solo no da la «independencia» de (NSU): para eso hace falta también un modelo
donde (NSU) valga para `r = 2`. El borrador `positive.md` afirma tenerlo si `V = L`; no lo he revisado.

## Qué he verificado y cómo

| Líneas | Contenido | Método |
|---|---|---|
| 8–31, 424 | Enunciado y Corolario 2 | Lectura; enunciados de #1167 y #1218 en las copias locales del proyecto |
| 41–44 | (F1), (F2) | Fuentes secundarias enlazadas abajo |
| 45–47 | (F3), (F4) | (F3): prueba directa con una inmersión supercompacta. (F4): EHMR84, (17.32), p. 100 |
| 48 | (F5) | EHMR84, Teorema 20.2, p. 110 (enuncia algo más fuerte), y su prueba, pp. 111–113 |
| 49–50 | (F6) | Prueba reconstruida (apéndice) |
| 51–67 | (F7) | Benhamou–Gitik, §1, pp. 5–10. He rehecho además la propiedad de Prikry, el tipo de orden de `C` y 2b |
| 69–126 | Modelo, Lemas 2.5 y 2.6 | A mano |
| 128–215 | Marcos, Lemas 3.3 y 3.4 | A mano, rehaciendo cada paso |
| 217–263 | Lemas 4.2 y 4.4 | A mano; en 4.4(b), que `s_w` es función y que alguno está en `g` |
| 265–332 | Capas 0, 1 y 2, Lema 5.4 | A mano; dominios de `E`, `a` y `F_k`, hipótesis de 3.3 y 4.4 en cada capa |
| 334–422 | 6.1–6.4 | A mano y con `check_inference.py`, con pruebas de mutación (quitar hipótesis hace fallar la conclusión) |

La ausencia de 4-conjuntos homogéneos en las dos coloraciones concretas la he comprobado a mano y por fuerza bruta en
árboles finitos (1 030 266 cuaternas).

## Qué no he verificado directamente

- No he leído los artículos originales de Laver, Solovay ni Magidor. (F1) lo he cotejado con Fuchs, Hamkins y Reitz
  ([arXiv 1107.4776](https://arxiv.org/pdf/1107.4776), §7) y (F2) con Goldberg
  ([arXiv 2006.03293](https://arxiv.org/pdf/2006.03293), Cor. 6.3.2).
- Es una revisión a mano, no una formalización. El programa cubre solo las deducciones finitas de 6.1, 6.2 y 6.4, no los
  Lemas 2.5, 3.3 y 4.4.

## Apéndice: prueba de (F6)

*Paso 1.* Hay medidas normales `⟨U_i : i < χ⟩` sobre `λ` con `⟨U_{i'} : i' < i⟩ ∈ Ult(V,U_i)` para todo `i`. Se construyen
por recursión. Si la recursión se detiene en `i < χ`, existe una sucesión *mala* de longitud `i`: una sucesión de medidas
normales sobre `λ` que no está en `Ult(V,U)` para ninguna medida normal `U` sobre `λ`. Sea `f(α)` una sucesión mala de
longitud `i` sobre `α`, si la hay. Sea `j : V → M` con punto crítico `λ` y `M^{2^λ} ⊆ M`. `V` y `M` coinciden en qué
sucesiones sobre `λ` son malas, así que `j(f)(λ)` es mala. Sean `D = {X ⊆ λ : λ ∈ j(X)}` y `k([h]_D) = j(h)(λ)`. Como el
punto crítico de `k` es mayor que `λ`, se tiene `[f]_D = j(f)(λ)`, luego `j(f)(λ) ∈ Ult(V,D)`: contradicción.

*Paso 2.* Se eligen `A_i ∈ U_i` disjuntos dos a dos y `f_i` con `[f_i]_{U_i} = ⟨U_{i'} : i' < i⟩`. Por el teorema de Łoś,
para `U_i`-casi todo `α` se cumple lo siguiente: `f_i(α)` es una sucesión de `i` medidas normales sobre `α`, y para todo
`i' < i` se tiene `A_{i'}∩α ∈ f_i(α)(i')` y `f_{i'}↾α` representa `f_i(α)↾i'` en la ultrapotencia por `f_i(α)(i')`. Se
reduce cada `A_i` a esos `α` por recursión en `i`, porque la condición solo menciona los `A_{i'}` con `i' < i`, ya
reducidos. Se pone `U(λ,i) = U_i`, `U(α,·) = f_i(α)` si
`α ∈ A_i` y `α > 2^χ`, y `o(α) = 0` en los demás casos. La sucesión resultante es coherente y `o(λ) = χ`. ∎
