# Review 5 (independent, hostile referee, combinatorics) — verbatim

Delegated review (Claude Opus 5.6, maximum effort), 2026-12-22. The reviewer received only `counterexample.md` (as of
commit `859626a`) and a task description, without the sources, and was told to try to break the proof. The report is
reproduced below as written, in Spanish; only local absolute paths have been shortened. Line numbers refer to that version
of `counterexample.md`. All findings were applied afterwards (RESEARCH.md §5). The scripts that the reviewer mentions are
in `checks/review5/`.

---

# Informe de arbitraje de `counterexample.md`

Texto revisado: «The negative stepping-up lemma for pairs can fail». Los números de línea son los de ese archivo.

## 1. Veredicto

**La prueba es correcta tal como está, si se aceptan los hechos citados en su sección 1. No hay ningún hallazgo mayor.**

He recorrido las secciones 2 a 6 línea a línea intentando romper cada paso y no lo he conseguido. Quedan dos hallazgos menores (una cita que es falsa tal como está escrita y una palabra que falta en 2.2) y dos detalles de redacción. Los cuatro se corrigen con una línea y ninguno cambia el argumento.

## 2. Hallazgos

Criterio: MAYOR rompe la prueba o deja un hueco real; MENOR es una afirmación falsa o insuficiente tal como está escrita, reparable en el sitio; DETALLE es redacción.

### MAYOR

Ninguno.

### MENOR

**M1. Sección 1, (F7.2), línea 61. La igualdad `G = {p : κ(p) ⊆ C y C∖κ(p) ⊆ B(p)}` es falsa para las condiciones que define el propio F7.**

- *Por qué falla.* F7 no exige que `B(t_k)` contenga solo puntos de orden menor que `o(κ(t_k))`. Sea `β = c_{ω²+ω}`. Entonces `o(β) = 1`, y por debajo de `β` está `c_{ω²}`, de orden 2. La condición `p = ⟨⟨β, β∖(2^χ+1)⟩, ⟨λ, λ∖(β+1)⟩⟩` cumple `κ(p) ⊆ C` y `C∖κ(p) ⊆ B(p)`. Pero `p` fuerza que `C∩β` tenga tipo `ω`, y su tipo es `ω²+ω`. Luego `p ∉ G`.
- *Origen.* En la fuente (Benhamou–Gitik, Prop. 1.4) la igualdad aparece después de restringirse a un conjunto denso de condiciones (p. 8). El texto omite esa restricción.
- *Alcance.* No afecta a la prueba. (2.3) solo usa la inclusión trivial. El Lema 2.5 (línea 112) solo necesita esto: si `q ∈ G_α` y `C∖(α+1) ⊆ B`, entonces `q⌢B ∈ G`. Es cierto. Si `r ∈ G` extiende a `q⌢A` y fuerza `C∖(α+1) ⊆ B`, los conjuntos de `r` por encima de `α` están contenidos en `B` módulo sus filtros. Al reducirlos se obtiene una extensión directa de `r` por debajo de `q⌢B`, y por densidad alguna está en `G`.
- *Corrección.* Añadir a F7: «usamos solo condiciones con `B(t_k) ⊆ {β : o(β) < o(κ(t_k))}` y `A ⊆ {β : o(β) < χ}`, que forman un conjunto denso».

**M2. Sección 2.2, líneas 78–81. Falta decir que `μ` es singular.**

- *Por qué falla.* Las propiedades pedidas (límite fuerte, `cf μ = ω`, `2^μ = μ⁺`) también las cumple `μ = ω` si en `V` vale CH. Con esa elección `χ = ω₁ = 2^ω`, así que `(2^ω)⁺ < χ` es falso y F5 no se puede aplicar. Además, el Teorema 1(b) sería falso en ZFC (variante (a) de la sección 5).
- *Corrección.* Escribir «a *singular* strong limit cardinal `μ < λ`». La reflexión funciona igual, porque `ν = ℶ_ω(λ)` es singular.

### DETALLE

**D1. Lema 4.4(b), línea 242.** La hipótesis «every element of `X*` is a limit point of `𝔛`» no se usa. Basta con que `y` sea punto límite de `𝔛` y de `𝔛*`. Se puede quitar.

**D2. Definición 3.2 y Lema 3.3, líneas 145–154 (también 295–296 y 312).** «`𝔛*` captures `F`» está definido para funciones con dominio `[X*]^{≤3}×λ`, pero ahí `F` tiene un dominio mayor. Debe decir «captures `F↾([X*]^{≤3}×λ)`», como ya hace la línea 151.

## 3. Qué he verificado y cómo

### Sección 2 (a mano)

- (2.2), (2.3), Lema 2.5 y Lema 2.6. En 2.5, `T` da un valor (por densidad) y solo uno (por compatibilidad).
- En 2.6, una `H` 0-homogénea de tamaño `λ` produce `χ` valores de `v`, porque cada clase tiene tamaño menor que `λ`.

### Sección 3

- **(3.1) y (3.3), a mano.** `p ∪ r` es función: sobre `D_t` ambas están dentro de `p' ∪ r`, y fuera de `D_t` la condición `r` no tiene soporte. `Θ` toma a lo sumo `2^λ` valores, y todo `t∪r` es segmento inicial de un 6-conjunto.
- **Claims A y B, y `π*` bien definida y biyectiva: a mano y con SAT.** He codificado todas las relaciones de equivalencia invariantes por patrón, con la transitividad impuesta en los 36 760 patrones de tres conjuntos. Uso dos índices por tamaño, y bastan porque ningún enunciado menciona más de dos. Resultado: 1844 consultas y ningún contraejemplo. Los 14 conjuntos `d_n(ι)` posibles son realizables, así que la comprobación no es vacía.
- **`𝔛*` extiende a `𝔛` y captura `F`; Lema 3.4: a mano.** En 3.4 los soportes son disjuntos porque `w ∉ T`.

Casos límite:

- `t = ∅`: `d(ι) = ∅`, todo cae en `S*(∅)` y ahí `π*` es la identidad.
- Coordenadas repetidas: `x_t` puede repetir valores. En (C2) basta elegir un `ι_x` por coordenada, y `N(t) = N(t')` garantiza que la copia es una condición.
- Elementos comunes a `t` y `r` en posiciones distintas, como `{1,2}` y `{2,3}`: son patrones ordinarios y entran en la comprobación SAT.
- `S(u) = ∅`: se admite (`λ_n = 0`). El `0` añadido a cada `D_t` acaba en `S*(∅)` por la Claim B, así que no estorba.

### Sección 4

- **4.1, 4.2 y 4.4(a), a mano.** La unión de menos de `λ` condiciones de `g` está en `V_0` y en `g`.
- **4.4(b), a mano y con simulación.** Hice 30 000 pruebas aleatorias sin fallos. Incluyen `w°` fuera de `X*`, `w = w°`, `Z` vacío, `Z` con puntos por encima de `y`, y `S(u)` con `u ⊄ X*` que corta a los `S*(·)`.

Respuestas a las preguntas del encargo:

- *¿Es consistente `s_w`?* Sí. Una coordenada común está en `S(u) ∩ S*(u')`, lo que obliga a `u = u' ⊆ Z∪{w}`, y ahí ambos trozos copian el mismo bit de `r°`.
- *¿Está en `V_0` la sucesión `⟨r_w⟩`?* Sí. Se define a partir de `q`, `r`, `Z`, `w°`, `y`, `𝔛` y `𝔛*`, que están en `V_0`. El genérico `g` solo interviene al elegir `q`, `r` y `w°`.
- *¿Se conservan los límites?* Sí. Por (C1) y (C2), `f̂_w(q)` fuerza para `w` los mismos valores que `q` para `w°`.
- *¿Importa si `w°` está en `X*`?* No. Solo se usa `w° ∈ X(y,Z)`.

### Sección 5 (a mano)

- **Cardinales.** `ν_2 = ℶ_1(λ)`, `ν_1 = ℶ_6(λ)`, `ν_0 = ℶ_11(λ)` y `ℶ_5(ν_0)⁺ = ℶ_16(λ)⁺ ≤ κ`. Cada `X_k'` conserva el tipo de orden `ν_k⁺`.
- **Sin circularidad.** El orden es `ċ → h → F_0 → 𝔛_0 → 𝓤^0 → ε → E → Ê → F_1 → 𝔛_1 → 𝓤^1 → â → a → Â → F_2 → 𝔛_2 → 𝓤^2`. Cada objeto usa solo los anteriores.
- **Dominios.** `E(z;y)` pide `z ∈ X_0`, `y ∈ X_0'`; `a(y)` pide `y ∈ X_1'`. Las inclusiones de la línea 315 cubren todos los usos.
- **Lema 5.4.** Comprobadas las cuatro cláusulas para `k = 0, 1, 2`. En `k = 2` hace falta (4.1) para `F_1`, con `t = {z}` en (ii) y `t = ∅` en (iii), y ambas están disponibles.

### Sección 6 (a mano y con la simulación de la sección 4)

- **6.1, caso `ε ≠ 0`.** `{x_1,x_2,y}` sale de (5.10) en `b_2`; `{x_1,x_3,y}` y `{x_2,x_3,y}`, de (5.10) en `b_3`; `{x_1,x_2,x_3}` se reduce a la primera por la tipicidad de `x_3`.
- **6.1, caso `ε' ≠ 0`.** `{y,y_2,y_1}` sale de (5.10) en `b_2`. `{y,y_1,y_0}` y `{y_2,y_1,y_0}` salen de (5.10) en `b_3`, con `E(y;y_1) = a*^>_{b_1}` y `E(y_2;y_1) = a*^>_{b_2}`. `{y,y_2,y_0}` se reduce a la primera por la tipicidad de `y_0`. La segunda igualdad necesita `a(y_2) = a*`, y para eso está la capa 2.
- **6.2 y 6.3.** (6.2) y (6.3) son correctas también para `j = χ` y `k = χ`. `𝓑 ∈ 𝓕` por normalidad, y todos los conjuntos que se intersecan son menos de `λ`.
- **6.4.** Las tres clases agotan las ternas, y las que usan `y` son los casos `i = χ` y `k = χ`. En la clase 2, `i < j` usa `a*^<_b` e `i > j` usa `a*^>_b`: el orden es el correcto. El tipo de orden es `λ+1`.

### Hipótesis que son imprescindibles

Buscando contraejemplos he visto que estos lemas fallan si se quita una hipótesis. El texto la comprueba en cada uso.

- **Lema 2.5 con `|S| = λ`:** falla para `τ` = primer elemento de `C` después de `α`.
- **Lema 3.4 con `Y ∉ V_0`:** falla para `Y = {w : r_w ∉ g}`.
- **Lema 4.4(b) sin `ê_{w°}(r°) ⊆ q`:** `s_w` deja de ser función en el 31 % de las pruebas.

## 4. Caso concreto

Sean `f_x : λ → 2` las funciones de Cohen, `δ(x,x')` el primer nivel en que difieren y `v(ξ) = min{v : ξ < c_v}`. En una terna, un punto se separa primero (nivel `low`) y los otros dos después (nivel `high`). El color es `e(v(low),v(high))` si `v(low) < v(high)` y el punto que se separa primero es el menor (`c_mín`) o el mayor (`c_máx`); en otro caso es 0. Con `u = v(δ(z,y))`, las definiciones dan:

| Objeto | `c_mín` | `c_máx` |
|---|---|---|
| `E(z;y)(v)` | `e(u,v+1)` si `z<y` y `u≤v`; si no, 0 | `e(u,v+1)` si `z>y` y `u≤v`; si no, 0 |
| `a^<_b(v)` | `e(b+1,v+1)` si `v>b`; si no, 0 | 0 |
| `a^>_b(v)` | 0 | `e(b+1,v+1)` si `v>b`; si no, 0 |
| `T_b` | `{v ≤ b} ∪ {v>b : e(b+1,v+1)=0}` | igual |

El conjunto `H ∪ {y}` de la prueba es 0-homogéneo de verdad:

1. Tres puntos en `H_j`: los dos niveles caen en el intervalo `v_j+1`, color 0.
2. Dos en `H_j` y uno en otra rama: los niveles caen en `b+1` y `v_j+1`, y `e(b+1,v_j+1) = 0` porque `v_j ∈ T_b`.
3. Tres ramas distintas: los dos niveles caen en `b+1`, color 0.

No contradice a `e`, porque ninguna terna compara `v_i` con `v_j`.

También lo he simulado con 12 funciones `e` independientes, una por cada patrón de orden y de lado. En 136 conjuntos, las 71 598 ternas tienen color 0. Los 8000 4-conjuntos del Lema 6.1 salen homogéneos y los 40 208 valores de `E` coinciden con la fórmula. Como control, un cluster en un nivel fuera de `T_b` da colores distintos de 0 en las 135 pruebas.

## 5. ¿Demuestra demasiado?

No. En cada variante que ZFC refuta, la prueba se para en un paso identificable.

| Variante | Qué dice ZFC (`λ` límite fuerte, salvo en (d)) | Dónde se para la prueba |
|---|---|---|
| (a) `θ` colores con `cf λ ≤ 2^θ` (incluye `χ ≤ 2^ω`) | `2^λ ↛ (λ,(4)_θ)³` | 6.1: no caben `(2^θ)⁺` índices `b(ξ)` en `χ` |
| (b) Dos objetivos infinitos | `λ ↛ (λ,(3)_ω)²` implica `2^λ ↛ (λ,ω,(4)_ω)³` | 6.1, caso `ε' ≠ 0`: haría falta una cadena descendente infinita `y > y_2 > y_1 > …` |
| (c) `λ⁺` en lugar de `λ+1` | `2^λ ↛ (λ⁺,4)³` | 5.4 y 6.3: solo hay puntos típicos respecto de `Z` con tamaño menor que `λ` |
| (d) `λ` regular | `λ ↛ (λ,(3)_ω)²` implica `2^λ ↛ (λ,(4)_ω)³` | 6.2: con `χ = λ` no se pueden hacer seguros a la vez `λ` conjuntos `B_α(s_i;s_j)` |
| (e) Exponente 4 | Si `cf λ = χ ↛ (χ,(3)_ω)²`, entonces `2^λ ↛ (λ,(5)_ω)⁴` | 6.4: aparece la clase «dos puntos en `H_i` y dos en `H_j`», cuyo color depende de `(v_i,v_j)` |
| (f) Objetivo 3 en lugar de 4 | Verdadero y trivial: una terna de color `n` ya es homogénea | No aporta información |
| (g) `λ` colores | `2^λ ↛ (4)³_λ` | 2.5 y 4.3: necesitan menos de `λ` valores |

Por qué son falsas, sobre `^λ2` y con la notación de la sección 4 de este informe:

- **(a)** Sea `d : [χ]² → θ` sin ternas homogéneas. Color 0 si `v(low) = v(high)`; si no, `d(v(low),v(high))` junto con el lado hacia el que va el punto que se separa primero. En un conjunto 0-homogéneo todos los niveles quedan bajo un mismo `c_v`, y su tamaño es menor que `λ`.
- **(b)** Color 1 si el punto que se separa primero no es el menor; si no, `e(low,high)`. Un conjunto infinito de color 1 tendría un `x_0` y tres puntos posteriores con niveles `δ(x_0,·)` crecientes, y entre esos tres se separaría primero el menor. Aquí `T_b = ∅` para todo `b`.
- **(c)** Color 1 si el mayor se separa primero hacia la izquierda y, de los otros dos, el mayor va a la derecha. No hay 4-conjuntos de color 1, y todo conjunto de tamaño `λ⁺` tiene una terna de color 1 porque `2^{<λ} = λ`.
- **(d)** Las ternas no monótonas en el orden lexicográfico llevan dos colores propios. Las monótonas llevan `e` de sus dos niveles junto con su tipo, o 0 si `e` vale 0. Un conjunto 0-homogéneo de tamaño `λ` es monótono y, por regularidad, contiene un peine de longitud `λ`, que es 0-homogéneo para `e`.
- **(e)** Las cuaternas 2+2 llevan `e` de los niveles de sus dos parejas; las 1+3, `e` de sus niveles medio y alto; en familias de colores distintas. Un conjunto 0-homogéneo de tamaño `λ` da `χ` valores de `v` 0-homogéneos para `e`.
- **(g)** Color `(low, high, lado)`.

La parte finita de (a)–(e) y (g) está comprobada por fuerza bruta. El umbral también encaja: la prueba vale para `θ < μ` colores, y para `θ = μ` el enunciado es falso porque `2^μ = χ`.

En la literatura consultada el lema negativo general se enuncia para `r ≥ 3`, así que no contradice este caso `r = 2`.

## 6. Lo que no he podido verificar

- **F1, F2, F7.1 y F7.3** los acepto por la literatura. He contrastado F7 con Benhamou–Gitik (arXiv 2009.12774, sección 1), pero no he vuelto a demostrar la propiedad de Prikry ni el tipo de orden de `C`.
- **F5** está confirmado en Garti–Hayut–Shelah (arXiv 2502.16625, Teorema 0.1, que remite a EHMR84, Teorema 20.2) y demostrado en el apéndice. No he visto el libro, así que no confirmo la página 110.
- **El enunciado de #1167** no lo he cotejado con la web, por la restricción del encargo.
- **No hay formalización completa.** SAT cubre solo las Claims A y B y `π*`. Las simulaciones son finitas y sirven para detectar errores de signo, de orden o de consistencia.

## Apéndice. Pruebas propias de F5 y F6

**F5.** Sean `μ` singular, `2^μ = μ⁺`, `⟨A_γ : γ < μ⁺⟩` una enumeración de `[μ⁺]^μ` y `⟨μ_i : i < cf μ⟩` cofinal en `μ`. Se define `c(·,α)` por recursión en `α`.

1. Se escribe `{γ < α : A_γ ⊆ α}` como unión de conjuntos `Γ_i` con `|Γ_i| ≤ μ_i`. Sea `f_i(β) = {β' < β : c(β',β) = 1+i}`; por inducción, `|f_i(β)| ≤ μ_i`.
2. Por el teorema de conjuntos libres de Hajnal, aplicado a índices `ξ < μ_i⁺⁺`, hay un conjunto `B_i` con `|B_i| ≤ μ_i` que corta a todos los `A_γ`, `γ ∈ Γ_i`, y tal que `β' ∉ f_i(β)` para `β, β' ∈ B_i`.
3. Se pone `c(β,α) = 1+i` para el menor `i` con `β ∈ B_i`, y 0 si no hay ninguno.

No hay ternas de color `1+i`, por la libertad de `B_i`. Si `H` fuera 0-homogéneo de tamaño `μ⁺`, sus primeros `μ` elementos serían un `A_γ`, y un `α ∈ H` suficientemente grande daría un color distinto de 0.

**F6.** Sea `⟨U_i : i < χ⟩` creciente en el orden de Mitchell sobre `λ`; existe porque `λ` es supercompacto. Sean `f^j_i` con `[f^j_i]_{U_j} = U_i` para `i < j`. Por recursión en `j` se eligen conjuntos disjuntos `A_j ∈ U_j`, con elementos mayores que `2^χ`, tales que para `α ∈ A_j` e `i' < i < j`:

- `f^j_i(α)` es una medida normal sobre `α` que contiene a `A_i ∩ α`;
- `[f^i_{i'}↾α]` calculado con `f^j_i(α)` es `f^j_{i'}(α)`.

Se pone `U(λ,i) = U_i`, y `o(α) = j`, `U(α,i) = f^j_i(α)` si `α ∈ A_j`; en los demás `α < λ`, `o(α) = 0`. La coherencia es el teorema de Łoś.

## Reproducibilidad

Los scripts están en `comprobaciones/`. El primero necesita `python-sat`; los otros tres, solo Python 3.

- `1_sat_lema33.py`: Claims A y B y `π*`.
- `2_transfer.py`: Lema 4.4(b) con control negativo.
- `3_niveles.py`: caso concreto, Lema 6.1 y sección 6.4.
- `4_demasiado.py`: coloraciones de la sección 5.

Para contrastar las citas hice dos búsquedas web genéricas y descargué cuatro PDF públicos. No he enviado nada del texto a ningún servicio, no he visitado erdosproblems.com y no he usado subagentes.

Fuentes consultadas:

- [Benhamou–Gitik, *Sets in Prikry and Magidor Generic Extensions*](https://arxiv.org/pdf/2009.12774), para F7.
- [Garti–Hayut–Shelah, *On a problem of Erdős and Hajnal*](https://arxiv.org/pdf/2502.16625v2), para F5.
- [Tesis MoL-2021-07 del ILLC](https://eprints.illc.uva.nl/id/eprint/1797/1/MoL-2021-07.text.pdf), Teorema 4.18, para el lema negativo con `r ≥ 3`.
- [Beers, *A Comparison of Pair and Triple Partition Relations*](https://arxiv.org/pdf/1904.07790): solo miré las primeras páginas y no la uso.
