# Reconstrucción propia antes de consultar el anexo y la prueba

24 de diciembre de 2026 UTC. Conozco el mandato y por ello las estrategias propuestas. Hasta aquí he leído como fuentes del enunciado únicamente los dos ficheros de Formal Conjectures, revisión e67fd72ee1f47cc0f1056536be90f642ba124d55, conservados en referencia/formal-conjectures. No es una lectura ciega. No se usa la prueba pendiente.

Fijado externamente un universo u, S(u) afirma que para todo r natural con 2 ≤ r, para todo λ de Cardinal.{u} con ℵ₀ ≤ λ, para todo γ de Ordinal.{u} con 2 ≤ γ, para toda función κ de γ.ToType a Cardinal.{u} tal que ∀ i, (r : Cardinal.{u}) < κ i, se tiene

    P(2^λ, r+1, γ, i ↦ κ i + 1) → P(λ, r, γ, κ).

P(μ,n,γ,ν) cuantifica primero todo A : Type u con #A = μ, luego toda función c del subtipo de Finset A de cardinal exactamente n a γ.ToType. Después elige i : γ.ToType y H : Set A con #H = ν i. Para todo s : Finset A y toda h : s.card = n, si la coerción de s a conjunto está incluida en H, c(⟨s,h⟩) = i. El mismo i determina el tamaño y el color. Los universales de A,c se reabren en cada flecha. Ningún testigo tiene que ser común a ambas. No hay inyectividad, sobreyectividad ni regularidad exigida. No se acota κ por λ. La suma es cardinal, absorbe uno en los infinitos. Para el subcaso r=2, γ=ω, κ(0)=λ, κ(i)=3 en el resto, negar S requiere que en un único universo coexistan la flecha para todas las coloraciones de ternas con objetivos λ,4,… y una coloración mala de pares con objetivos λ,3,….

Prueba de borde. Si se permite un solo color y λ=ℵ₀, κ=ℵ₁, r=2, la premisa se reduce a ℵ₁ ≤ 2^ℵ₀ por Cantor y elección, la conclusión a ℵ₁ ≤ ℵ₀. Manteniendo dos colores pero permitiendo un objetivo r, para (2,ℵ₁) basta una terna roja, o en su defecto cualquier parte de tamaño ℵ₁ es azul. Todos los pares azules en ω refutan la conclusión. Ninguna de las dos alteraciones refuta S. La variante de la fuente llamada infinite_targets_needs_bound también retira la hipótesis γ≥2. Su ejemplo no establece que haga falta la cota manteniendo los dos o más colores.

Q deberá expresar la lectura interna con los naturales, colores, funciones, conjuntos finitos y biyecciones del dominio. En un modelo no estándar no puedo variar r solo por los numerales externos. La equivalencia con S(u) en un universo particular no reemplaza el paso para modelos arbitrarios.
