# Dictamen privado sobre Erdős #1167

En la metateoría de Lean, **si es consistente ZFC con el grado $D_{18}$, ZFC no demuestra la sentencia del problema ni su negación**. Para el signo positivo basta la consistencia de ZFC. No se afirma que la hipótesis del signo negativo sea necesaria.

El grado pide un cardinal no numerable $\kappa$ con una medida normal, fina y $\kappa$-completa en $\mathcal P_\kappa(X)$ para **un solo soporte**. Su tamaño es $\theta_{18}(\kappa)$, donde $\theta_0(\kappa)=\kappa$ y $\theta_{i+1}(\kappa)=2^{\theta_i(\kappa)}$. La iteración es finita. El soporte, el cardinal y el ultrafiltro son objetos de la teoría cuya consistencia se supone.

[Mapa de ambas ramas](MAPA.html) · [Guía](GUIA-1167.md) · [Artículo](paper/1167.pdf) · [Resultados por afirmación](COBERTURA.tsv) · [Verificación](REPRODUCE.md)

## 1. Qué se certifica

$T$ es la unión de ZF y la sentencia de elección. $Q$ es la traducción al lenguaje de la pertenencia con igualdad de la implicación universal de [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/e67fd72ee1f47cc0f1056536be90f642ba124d55/FormalConjectures/ErdosProblems/1167.lean). $SC$ pide un supercompacto, con todos los soportes para el mismo cardinal. Las tres definiciones, los dos esquemas y el cálculo de las derivaciones están desarrollados en la [especificación](ESPECIFICACION.md).

**Formalizado y reproducido.** La ejecución limpia [`f68bf003b965fa3570dff9e25b719592`](logs/acceptance.json) terminó con código 0. La entrada de programas es [CODE.sha256](CODE.sha256), con huella `4461620d79bfc90090b451cfedb45fe6fd33d13ee790eb2ab6d5784e09d92e19`. La [última versión del manifiesto de entrada del núcleo](evidence/core/INPUT.sha256) y el [registro exterior del proceso](evidence/core/runner.log) identifican esa comprobación. No queda una transición esencial apoyada solo en prosa entre las premisas y las cinco conclusiones pedidas. La repetición desde el archivo de entrega se documenta después del empaquetado, en un recibo aparte.

Los nombres se leen tras el prefijo `Erdos1167.Certificate.`. La primera columna identifica la fila de [COBERTURA.tsv](COBERTURA.tsv). Cada una de estas diez implicaciones tiene una sola premisa matemática.

| Fila | Premisa | Conclusión | Declaración y fuente |
| --- | --- | --- | --- |
| L003 | $\operatorname{Con}(T)$ | $\operatorname{Con}(T+Q)$ | [positive_relative_consistency](lean/Enlace/Positiva.lean#L20-L23) |
| L005 | $\operatorname{Con}(T)$ | $T\nvdash\neg Q$ | [positive_nonrefutability](lean/Enlace/Positiva.lean#L25-L28) |
| L004 | $\operatorname{Con}(T+SC)$ | $\operatorname{Con}(T+\neg Q)$ | [negative_relative_consistency](lean/Certificado/Negativa.lean#L48-L55) |
| L002 | $\operatorname{Con}(T+SC)$ | $\operatorname{Con}(T+Q)\land \operatorname{Con}(T+\neg Q)$ | [joint_relative_consistency](lean/Enlace/Conclusion.lean#L9-L15) |
| L001 | $\operatorname{Con}(T+SC)$ | $(T\nvdash Q)\land(T\nvdash\neg Q)$ | [independence_of_zfc](lean/Enlace/Conclusion.lean#L17-L23) |
| L131 | $\operatorname{Con}(T+D_{18})$ | $\operatorname{Con}(T+\neg Q)$ | [Finite.negative](lean/Fragmento/Final.lean#L37-L42) |
| L130 | $\operatorname{Con}(T+D_{18})$ | $\operatorname{Con}(T+Q)\land \operatorname{Con}(T+\neg Q)$ | [Finite.joint](lean/Fragmento/Final.lean#L44-L48) |
| L129 | $\operatorname{Con}(T+D_{18})$ | $(T\nvdash Q)\land(T\nvdash\neg Q)$ | [Finite.independence](lean/Fragmento/Final.lean#L50-L54) |
| L132 | $\operatorname{Con}(T+D_{18})$ | $\operatorname{Con}(T+\neg Q+\neg\mathrm{GCH})$ | [Finite.no_gch](lean/Fragmento/Reunion.lean#L27-L38) |
| L133 | $\operatorname{Con}(T+SC)$ | $\operatorname{Con}(T+SC+\neg Q+\neg\mathrm{GCH})$ | [Finite.retained](lean/Fragmento/Reunion.lean#L40-L55) |

Las otras cuatro implicaciones sometidas al control especial de forma son [L134](lean/Fragmento/Reunion.lean#L57) y [L148–L150](lean/Fragmento/Conclusion.lean). L134 dice que, bajo su propia consistencia, $T+SC$ no demuestra $Q$. Las otras tres obtienen el signo negativo y los dos resultados conjuntos desde la consistencia de $T+B$, donde $B$ exige una medida hasta un cardinal límite fuerte por encima de $\kappa$. Esta ruta evita el colapso auxiliar de la ruta finita.

**Última inferencia.** Las consistencias son de dos extensiones por separado. [Logica, líneas 44–60](lean/Certificado/Logica.lean#L44-L60) debilita las derivaciones y usa la sentencia añadida para obtener una contradicción en cada extensión si $T$ demostrase el signo opuesto. La llamada a `assemble` se puede inspeccionar en [Conclusion, línea 23](lean/Enlace/Conclusion.lean#L23) y en [Final, línea 54](lean/Fragmento/Final.lean#L54). El control independiente [ControlFinal](lean/Enlace/ControlFinal.lean) escribe las teorías y los contextos con todas las variables. [Control](lean/Fragmento/Control.lean) consume las fórmulas adicionales.

## 2. Qué faltaba en 092f3818

La [reproducción de la revisión inicial](evidence/base/summary.log) y el [registro de tipos](evidence/base/signatures.log) respaldan teoremas condicionales de esa revisión. El modelo negativo y la estrategia de independencia ya se proponían en ella. El primer paso que no proporcionaban sus términos de Lean aparece al intentar aplicar las hipótesis ambientales en una estructura suministrada solo por consistencia.

| Rama | Qué puede aplicarse en la revisión anterior | Cómo se cubre el paso |
| --- | --- | --- |
| Positiva | L079 y L080 suponen GCH y cuadrado de Jensen para los singulares del universo de tipos. La conclusión lógica de L080 es la no derivabilidad de $\neg Q$. | Se construye el [modelo inicial](lean/Enlace/BienFundado.lean), se pasa al [constructible](lean/Enlace/Nucleo.lean) y se demuestra [la implicación universal](lean/Certificado/Caminatas.lean) en esa interpretación. |
| Negativa | L074–L076 suponen `FO.CohenSupercompact`. La mera consistencia no suministra ese objeto del universo de tipos, ni garantiza por sí sola una medida que decida subconjuntos nuevos. | [Completitud](lean/Certificado/Interna.lean#L125-L151) da una estructura numerable con los axiomas y las medidas internas. Se preparan los soportes necesarios y se efectúan las extensiones sobre esa estructura. [Negativa](lean/Certificado/Negativa.lean) vuelve al cálculo. |
| Común | L072 identifica la realización de $Q$ en el universo de conjuntos de Lean con el enunciado matemático. Una afirmación en ese universo no se transporta por identidad a un modelo arbitrario. | [Interna](lean/Certificado/Interna.lean) interpreta $Q,SC,T$ en relaciones de pertenencia arbitrarias. Los puentes de [lectura](ESPECIFICACION.md) comparan los testigos dentro de cada estructura. |

El razonamiento clásico del artículo y de su apéndice histórico se analiza por separado en [REVISION, §§3 y 7](REVISION.md). La ausencia del paso en el término de la revisión inicial no refuta ese argumento clásico. La prueba nueva evita depender de un metateorema externo que transporte la corrección del ejecutable entre universos. El [suplemento](paper/supplement.pdf) conserva la vía clásica e identifica sus resultados importados.

**Asimetría lógica.** En la rama positiva Lean demuestra incluso `positive_consistency` sin antecedente. El término de la implicación relativa ignora su premisa. La buena fundación se obtiene en la propia metateoría, sin usar como regla que la consistencia dé un modelo transitivo. Esta elección permite controlar todos los naturales de esa interpretación. En las ramas negativas el modelo inicial puede estar mal fundado desde fuera. Basta una instancia estándar con $r=2$, aunque el cuantificador de $Q$ recorra todos los naturales internos.


Por separado, [jensen_consistency](lean/Enlace/Constructible.lean#L62) obtiene la consistencia con las dos hipótesis internas de aritmética cardinal y clubes a partir de un modelo arbitrario. La lectura de los ordinales, los tamaños y las coloraciones es interna. El paso a través de [Fundacion](lean/Certificado/Fundacion.lean) en la vía elegida para toda $Q$ sirve para poder trabajar por inducción en las aridades estándar y cubrir los conjuntos internamente finitos. Ni siquiera en esa vía se identifica el conjunto potencia de la interpretación con el del ambiente.

## 3. Qué fuerza el contraejemplo

En la misma estructura y para el mismo $\lambda$ se verifican

$$
 \lambda\nrightarrow(\lambda,(3)_\omega)^2,\qquad
 2^\lambda\longrightarrow(\lambda,(4)_\omega)^3 .
$$

Es una instancia admisible. El color cero pide $\lambda$ en ambas escalas porque $\lambda+1=\lambda$ como cardinal. Los otros colores piden tres y cuatro. Existe una coloración de pares que impide **todos** los objetivos a la vez, mientras que **toda** coloración de ternas admite algún objetivo en su propio color. El número de colores es numerable e infinito. El [último paso semántico](lean/Certificado/Negativa.lean#L18-L40) usa esta familia concreta.

**Por qué una medida basta en la prueba de grado finito.** La teoría proporciona una medida al tamaño de una torre. La proyección permite reducir el soporte. Un forcing pequeño dispone primero la aritmética de un singular auxiliar y conserva el grado respecto de las nuevas potencias. La preparación acotada se hace por encima del umbral protegido. [Cabida](lean/Fragmento/Cabida.lean) controla el tamaño de la familia de ensayos para construir la medida de la extensión de Cohen. No se presupone que todo ese conjunto sea elemento del objeto de reflexión. Sus miembros se codifican individualmente. [Alfabeto](lean/Fragmento/Alfabeto.lean) reduce las trazas a las pequeñas y permite volver a las originales por acuerdo en un conjunto grande para la medida. Se obtiene la medida para el uso posterior en Magidor sin suponer indestructibilidad general.

**De dónde sale el 18.** La cota de los perfiles de Cohen consume una potencia. Tres pasos de homogeneización de configuraciones de seis puntos consumen cinco cada uno. Para superar la altura $1+3\cdot5=16$ se usan sitios a altura 17. El conjunto de ensayos está acotado por la potencia siguiente. Véanse [TresEtapas](lean/Certificado/TresEtapas.lean), [Perfil](lean/Fragmento/Perfil.lean) y [§§6–9](paper/1167.pdf). Aquí se explica una cota suficiente para esta prueba. No se ha establecido la menor altura posible.

**Controles que podrían haber cambiado el signo.**

- Un bit de Cohen proporciona una [función genuinamente nueva](lean/Attacks.lean#L14). [Tablas](lean/Certificado/Tablas.lean) representa funciones mediante nombres incluso cuando el tipo correcto solo está forzado por debajo de una condición.
- Una coloración de ternas puede ser nueva después de Magidor. [TernasMag](lean/Certificado/TernasMag.lean) toma la coloración interna arbitraria. Se controlan decisiones uniformes, inserciones y ambas orientaciones antes de construir el conjunto homogéneo. Las cotas de antigüedad de funciones pequeñas no se aplican a todas esas coloraciones.
- Restringir una flecha positiva a la potencia del suelo daría una base equivocada si no se controla el transporte. [Intervalo](lean/Fragmento/Intervalo.lean) y [Perfil](lean/Fragmento/Perfil.lean) hacen la comparación en el modelo final. El resultado paramétrico L135 vale para cada $d\ge17$ con entrada $\operatorname{Con}(T+D_{d+1})$. Da $\lambda^{+d}\le 2^\lambda$, sin imponer igualdad con ese sucesor iterado.
- Un argumento de cuadrado que usara solo una cota cardinal no estricta perdería la cota ordinal. [Attacks](lean/Attacks.lean#L38-L48) separa las cotas, y [Clubes](lean/Enlace/Clubes.lean) transfiere los datos necesarios a la lectura interna.
- Una comprobación de contradicción limitada al contexto vacío podría ser insuficiente en otra teoría. [Logica](lean/Certificado/Logica.lean) explica el papel de la existencia de un objeto en ZF e incluye un contraejemplo para el caso sin esa garantía.

En [REVISION.md](REVISION.md) se desarrolla cada intento de refutación con el lema decisivo. [Los ataques escritos al principio](evidence/ataques-iniciales.md) preceden al contraste con la prueba de referencia. Se conocía de entrada la estrategia propuesta. Son reconstrucciones propias en una misma sesión.

## 4. Qué significa que se ha debilitado la entrada

- [L137, L138](lean/Fragmento/Final.lean#L14-L28) y [L151](lean/Fragmento/Conclusion.lean) llevan de la consistencia con $SC$ a la de $B$ y de esta última a la de cada $D_n$ fijo. [L140–L142](ESPECIFICACION.md) comparan los tres niveles de lectura del grado finito.
- [L146 y L147](lean/Fragmento/Separacion.lean) prueban que, si $T+D_n$ es consistente, también lo es con $\neg B$ y $\neg SC$ a la vez. En particular $T+D_n$ no demuestra esas hipótesis fuertes. [L144 y L145](lean/Fragmento/Escalon.lean) separan $D_n$ de $D_e$ cuando $e\ge n+3$.
- La comparación estricta entre **consistencias aritmetizadas** se argumenta en papel en [§10.4](paper/conclusions.tex#L162-L221), bajo hipótesis y convenciones efectivas concretas. Requiere el paso uniforme por los códigos de los esquemas, la satisfacción en una estructura de conjunto y la segunda incompletitud. No es una consecuencia automática de las dos separaciones formales anteriores. Ninguna de las tres comparaciones da una cota inferior de consistencia para $T+\neg Q$.

La prueba no obtiene el signo negativo desde $\operatorname{Con}(T)$ sola. La primera obligación de esa posible mejora en la ruta actual sería sustituir la [entrada con medida](lean/Fragmento/Final.lean#L30-L35) por una construcción realizable desde la teoría más débil. Tampoco basta levantar sin preparación una medida antigua por el método directo discutido en el artículo. Se describe allí el obstáculo para ese método, sin excluir otros.


## 5. Qué comprueban los informes

Los [29 pasos](logs/run.json) terminaron con código 0. [Lean](logs/fresh.log) reconstruyó desde un entorno vacío las 29 041 declaraciones de la unión de 245 cierres. [leanchecker](logs/leanchecker.log) repitió 449 módulos del proyecto y 503 de las bibliotecas específicas. El [grafo](logs/graph/summary.json) contiene 893 432 aristas distintas. [Lean4Lean de referencia](logs/lean4lean-original.log) y la [variante estricta](logs/lean4lean-strict.log) reconstruyeron cada uno 28 946 constantes después de reducir anotaciones de parámetros. [nanoda](logs/nanoda.log) comprobó 29 041 nombres en la exportación original. El [informe de concordancia](logs/coverage.json) conserva las huellas de los ejecutables y la exportación.

En los [168 casos](logs/mutations/counts.json) hubo 38 controles válidos, 118 rechazos por el motivo previsto y 12 comprobaciones semánticas. No quedaron casos inconclusos, omitidos ni errores del ensayo. En la [cobertura](COBERTURA.tsv) se distinguen 240 filas formalizadas y reproducidas, 9 que conservan las hipótesis ambientales, 4 en papel, 7 citadas, 7 pendientes fuera del teorema y 6 afirmaciones auxiliares refutadas.

La [lista de raíces](checker/roots.txt), los [tipos elaborados](logs/signatures.log) y el [grafo](logs/graph/roots.tsv) se contrastan por nombres, universos, firmas, supuestos, enlaces y sumas. Las catorce implicaciones finales llegan a `propext`, `Classical.choice` y `Quot.sound`. Los esquemas de ZFC y las hipótesis de cardinales grandes pertenecen a la teoría objeto. Véanse los [caminos a cada axioma](evidence/axiomas.json) y la [base de confianza](CONFIANZA.md).

**Refutaciones y controles.** Las variantes que admiten un solo color o un blanco de tamaño $r$ tienen contraejemplos reproducidos en [Sharp](lean/Sharp.lean). La [separación de índices](lean/Attacks.lean#L66) deja pasar un falso testigo. Los cambios de tipo y de argumento de un término se rechazaron desde entornos vacíos. Los ocho diagnósticos históricos de conversión que admite la implementación de referencia de Lean4Lean se tratan aparte en [el análisis de confianza](CONFIANZA.md). La variante estricta los rechaza. Hay código y reglas compartidos entre implementaciones. Ninguna de estas comprobaciones certifica el propio verificador.

**Problemas encontrados.** El intento incremental con una importación desactualizada, dos mutaciones cuyo primer resultado fue un agotamiento de recursos y el primer rechazo de la comparación de inventarios se conservan en [los diagnósticos de desarrollo](evidence/regression/README.md). En el último caso se añadieron al grafo las definiciones de $D_n$ y $B$ y el lector aún esperaba solo las dos anteriores, $SC$ y $Q$. Se corrigió la comprobación para exigir las cuatro, además de todas las raíces. Se ensayaron omisiones, sustituciones y duplicaciones. Ningún fallo de recursos se ha contado como rechazo matemático.

### Cómo interpretar una fila de la cobertura

- [COBERTURA.tsv](COBERTURA.tsv) se lee como texto tabulado UTF-8. L001–L245 corresponden en orden a las raíces. La firma de cada una transcribe el tipo impreso, con blancos compactados. El enlace de evidencia lleva a las líneas originales, incluidos los axiomas. La única elisión de prueba marcada con ⋯ en estas 245 firmas está en L036. Se puede consultar su expansión y la de dos sondas auxiliares en [BIBLIOTECAS](BIBLIOTECAS.md). La columna de universos da el número de parámetros de nivel de la declaración.
- La última columna indica en qué cierres de las 14 implicaciones se utiliza cada raíz. `T.pos` y `T.noRef` son consistencia positiva y no refutabilidad. `D`, `B` y `SC` identifican la hipótesis. `neg`, `joint` e `ind` indican consistencia negativa, consistencias conjuntas e independencia. `D.gap`, `SC.ret` y `SC.noQ` designan L132–L134. `auxiliar` indica que se ha comprobado el término fuera de esos catorce cierres. La [matriz sin abreviaturas](evidence/alcance.tsv) incluye también las cuatro definiciones de diagnóstico. La [tabla de integración](evidence/ensayos/integracion.tsv) documenta cada origen.
- «Formalizado bajo hipótesis» señala nueve declaraciones ambientales que, aunque comprobadas, aún no darían por sí solas el paso relativo. «Formalizado y reproducido» se refiere a la firma **con las hipótesis que constan en su fila**, incluidas las implicaciones de consistencia. «Refutado» se refiere a la afirmación que se ensaya, cuya negación o contraejemplo sí se acredita.
- B1–B2 son los controles de identidad en [Lean 4.36.0](logs/bridge.log) y A1–A8 son controles semánticos adicionales. Para estas diez filas se transcribe la firma fuente, con las variables de sección incluidas en A3. Los términos de esos controles se verifican en sus respectivos ensayos. No se les asigna por ello el alcance de las otras implementaciones del núcleo. P1–P4 son argumentos en papel, C1–C7 son antecedentes citados y U1–U7 son límites o cuestiones pendientes fuera de las implicaciones anteriores.
- La [tabla de alteraciones](MUTACIONES.tsv) recoge en otra fila por caso el control, la expectativa fijada de antemano y la respuesta real. No se suman sus filas a los teoremas. Las referencias con `#L` son números de línea. Si el lector local no abre una línea de un fichero de texto, se puede ir a ella en el editor.

## 6. Alcance externo y decisiones restantes

La formulación positiva y sus antecedentes, incluido el caso de caminatas, están contrastados en la [bibliografía](BIBLIOGRAFIA.md). Los tres depósitos de Yi Yu, el corolario 25.7 de EHMR y los trabajos consultados sobre #1218 no dan por sí solos el testigo de ambas flechas en este régimen. El modelo satisface $2^{\aleph_0}<\operatorname{cf}\lambda$ y $2^\lambda>\lambda^+$. La pregunta bajo GCH, los dos colores y los blancos exclusivamente infinitos tienen restricciones distintas. Se dejan explícitamente fuera las cuestiones pendientes U1–U7.

La [revisión 092f3818](https://github.com/jrusakie/erdos-1167/tree/092f3818bfd7bc0543532812620abf56ee525f65) ya contiene la propuesta de independencia y la idea del contraejemplo. La contribución del trabajo privado es conectar y comprobar los pasos de la prueba interna, reducir la entrada a un grado finito, cuantificar la potencia, demostrar los resultados de separación y dar la variante con un supercompacto superior. En la bibliografía consultada no se halló otra prueba del mismo par de signos en el régimen exacto. Los [límites de acceso](evidence/lecturas.tsv) y el carácter selectivo del rastreo impiden convertir esa observación en una afirmación de prioridad.

La atribución original y el papel de cada sistema constan en [PROVENANCE](PROVENANCE.md) y [NOTICE](NOTICE). Tanto la reconstrucción como las dos lecturas críticas corresponden a un único asistente de IA. La repetición de una ejecución en el mismo ordenador no constituye revisión de otra persona, reproducción en otra máquina ni veredicto editorial.

**Decisiones del autor.** La comprobación local no requiere decidir una publicación. Cualquier distribución futura necesitaría una decisión expresa sobre versión, destino, firma y atribuciones. Antes de redistribuir código ajeno conviene resolver en especial la licencia de las fuentes de Jensen descritas en [BIBLIOTECAS](BIBLIOTECAS.md). La entrega privada identifica sus objetos públicos y sus adaptaciones y no empaqueta esas fuentes completas. Quedan a criterio del autor la solicitud de revisión matemática y el eventual uso de los resultados en otros proyectos.
