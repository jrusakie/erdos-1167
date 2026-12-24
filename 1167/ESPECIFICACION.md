# Qué se ha formalizado

La especificación se fija por el [enunciado](checks/upstream/1167.lean.txt) y la [definición de la relación](checks/upstream/PartitionRelation.lean.txt) de The Formal Conjectures Authors, revisión e67fd72ee1f47cc0f1056536be90f642ba124d55. La [lectura inicial](evidence/lectura-inicial.md) quedó asentada antes de abrir el anexo y evaluar el certificado público. Este documento la confronta con los tipos y desarrolla el segundo nivel, el de una estructura arbitraria. El [control lógico](lean/Enlace/ControlFinal.lean) solo consume teoremas de biblioteca.

## 1. Qué significa una flecha

Fijado un universo `u`, sean $\mu$ un cardinal, $d$ un natural, $\gamma$ un ordinal y $\nu$ una familia de cardinales indexada por $I=\gamma.\mathrm{ToType}$. La relación $\mu\to(\nu_i)_{i\in I}^{d}$ tiene el siguiente orden de cuantificadores.

1. Para **todo** tipo $A$ de universo $u$ y toda prueba de $\#A=\mu$.
2. Para **toda** función $c$ desde el subtipo de conjuntos finitos de $A$ con prueba de tener exactamente $d$ elementos hasta $I$.
3. Existen un índice $i\in I$ y una parte $H$ de $A$ con **igualdad** $\#H=\nu_i$.
4. Para todo conjunto finito $s$ y toda prueba $h$ de $\#s=d$, si $s\subseteq H$ se tiene $c(\langle s,h\rangle)=i$.

Es el mismo $i$ en el tamaño y en el valor de la función. La coloración puede omitir colores. El orden de $I$ no interviene en la condición de homogeneidad. En el paso por `Arrow` se puede extender cualquier coloración a todos los conjuntos finitos eligiendo un valor fuera del dominio pertinente porque hay colores. La restricción es inversa en ese dominio. [Partition.lean](lean/Erdos1167/Partition.lean) lo demuestra junto con los transportes de tamaño e índices. Si una parte homogénea es mayor, la imagen de una inyección de un representante del cardinal objetivo sigue siendo homogénea y tiene exactamente ese cardinal.

## 2. La proposición S

Para todo natural $r\ge2$, todo cardinal $\lambda\ge\aleph_0$, todo ordinal $\gamma\ge2$ y toda familia $\kappa:\gamma.\mathrm{ToType}\to\mathrm{Cardinal}$, suponiendo $r<\kappa_i$ para **cada** índice,
\[
  2^\lambda\longrightarrow(\kappa_i+1)_{i<\gamma}^{r+1}
  \quad\Longrightarrow\quad
  \lambda\longrightarrow(\kappa_i)_{i<\gamma}^{r}.
\]
En Lean las cardinalidades, el ordinal de índices y los tipos $A$ de ambas flechas usan el mismo parámetro de universo. Las dos flechas abren sus propios cuantificadores sobre $A,c,i,H$. La familia se comparte. No se exige $\kappa_i\le\lambda$, regularidad, finitud de la paleta o infinitud de todos los tamaños. El $+1$ del tamaño es suma cardinal. Es el tamaño de una copia disjunta más un punto, igual al tamaño original en el caso infinito. El $+1$ del exponente es sucesor natural. Conservar el tipo de orden de un sucesor ordinal daría otra noción. Olvidar ese orden y medir el cardinal recupera justamente la suma cardinal.

El [comparador textual](checks/compare.py) valida dos instantáneas y altera por separado la relación y la línea principal. El [comparador elaborado](bridge/Bridge.lean) demuestra `relation_eq` y `statement_eq` por `rfl`. La segunda identidad toma solo el **tipo** del teorema externo. Al imprimir los axiomas de su demostración original se ve el control negativo que se exige en esa instalación aislada. El demostrador central no importa esa biblioteca. El puente usa Lean 4.36.0 y el certificado 4.34.1. La identidad de las dos copias fuente se controla por generación. No se identifican objetos compilados de dos versiones.

**Comprobaciones de borde.** Para $r=2$, $\lambda=\aleph_0$ y un solo color con objetivo $\aleph_1$, el continuo permite el tamaño superior, y la base inferior no. Si se permite un tamaño igual a $r$, basta la paleta de dos colores con objetivos inferiores $\aleph_1,2$. Toda terna del segundo color ya logra tres, o todas son del primero y hay una parte de tamaño $\aleph_1$. Abajo la coloración constante del primer color no cumple. Intercambiar los dos índices da el mismo ejemplo. La prueba ejecutable de ambos casos escoge como objetivo grande el propio continuo en vez de $\aleph_1$, con el mismo argumento y sin identificar estos cardinales. Véanse [Sharp](lean/Sharp.lean), [Attacks](lean/Attacks.lean) y [Literal](lean/Transfer/Literal.lean). La modificación de una comparación tipada solo muestra diferencia de formulación. Para afirmar falsedad se usa una demostración específica.

## 3. Lenguaje, cálculo y consistencia

Sea $D$ un tipo, $E:D\to D\to\mathrm{Prop}$ una relación cualquiera y $v:\mathrm{Fin}(n)\to D$ una valoración. La sintaxis de [Proofs.lean](lean/vendor/OAI/SetTheory/PartitionConsistency/Logic/Proofs.lean) tiene variables como únicos términos, igualdad, pertenencia, absurdo, implicación, conjunción, disyunción, universal y existencial. La negación es implicación al absurdo. La igualdad se interpreta por igualdad de elementos de $D$, la pertenencia por $E$. Una sentencia tiene contexto cero. En [SetLanguage.lean](lean/vendor/OAI/SetTheory/PartitionConsistency/Logic/SetLanguage.lean) las operaciones sobre conjuntos se expresan mediante fórmulas de grafos, sin símbolos de función adicionales.

Los ligadores añaden la última variable. Una renominación de las antiguas actúa bajo el ligador mediante `liftRen`, que fija la nueva posición final. La sustitución de una variable por la recién ligada es `instantiate`. Su efecto en valoraciones se prueba por inducción, en particular con `realize_rename`. [Completeness.lean](lean/vendor/OAI/SetTheory/PartitionConsistency/Logic/Completeness.lean) controla composición, identidad, `instantiate_rename` y `rename_instantiate`. Las reglas de introducción universal y eliminación existencial elevan las hipótesis, de modo que la variable final es fresca.

`Derives` es la relación inductiva de deducción natural clásica con hipótesis, debilitamiento, introducciones y eliminaciones, absurdo, reducción al absurdo, reflexividad, sustitución de iguales y renominación. Para una teoría $U$ de sentencias, $U[n]$ es su imagen por la única renominación desde el contexto vacío. Se define
\[
  \operatorname{Con}(U):=\forall n:\mathbb N,\quad
      \neg\mathrm{Derives}(U[n],\bot).
\]
La demostrabilidad de una sentencia desde $U$ se escribe en contexto cero. No se cuantifica sobre lo que un modelo arbitrario cree que es una demostración finita.

**Por qué importan los contextos.** Con una prueba de alguna existencia en $U$, si hubiese una derivación de absurdo en $n$ variables se podrían renombrar todas a la única variable de un contexto de longitud uno. Se debilita con el predicado de la existencia y se elimina ese existencial. Así se obtiene una derivación cerrada de absurdo. Para las extensiones de ZF se usa el axioma del vacío. [Logica.lean](lean/Certificado/Logica.lean) demuestra ambas direcciones y la separación `zero_variables_insufficient`. La teoría $\{\forall x\,\bot\}$ es insostenible con una variable. En contexto cero la interpretación vacía valida esa sentencia y excluye una derivación cerrada de absurdo en este cálculo.

**Paso por modelos.** `Derives.sound` se aplica a una valoración concreta. Para todos los contextos sobre un dominio habitado se puede elegir tal valoración. El teorema `Completeness.consistent_iff_has_countable_model` da la equivalencia con la existencia de una estructura no vacía, numerable desde fuera, con dominio en `Type 0`. En [Interna.lean](lean/Certificado/Interna.lean), `Internal.world_iff` y sus tres especializaciones hacen el paso para las teorías en cuestión. Su lado semántico exige todos los axiomas de ZFC. El vacío como **elemento** da ya un habitante del dominio. No se presupone que una estructura numerable tenga la pertenencia real ni que sus ordinales estén bien ordenados desde fuera.

## 4. La teoría T

$T$ es exactamente `OAI.PartitionConsistency.SetLanguage.ZF ∪ {OAI.PartitionConsistency.SetLanguage.AC}`. Otras teorías que aparecen en la biblioteca, en particular `TargetTheory`, no son la base del resultado. [`Internal.zfc_iff`](lean/Certificado/Interna.lean) identifica la satisfacción con las cláusulas siguientes. En esta tabla todos los objetos cuantificados son elementos de $D$ y $x\in y$ significa $E(x,y)$.

| Axioma | Condición de verdad |
|---|---|
| Extensionalidad | Los mismos miembros implican igualdad. |
| Vacío | Existe un elemento sin miembros. |
| Par | Para dos elementos existe el conjunto con exactamente esos miembros. |
| Unión | Para $A$ existe el conjunto de los miembros de los miembros de $A$. |
| Potencia | Para $A$ existe $P$ con $x\in P$ si y solo si todo miembro de $x$ pertenece a $A$. Solo varía $x$ en $D$. |
| Infinito | Algún conjunto contiene el vacío y es cerrado por $x\mapsto x\cup\{x\}$. |
| Fundación | Cada conjunto con miembros tiene un miembro disjunto de él. No se concluye buena fundación externa. |
| Separación | Para todo $m$, fórmula de $m+1$ variables, valoración de $m$ parámetros y $A$, existe el subconjunto exacto que satisface la fórmula con el último lugar ocupado por el candidato. |
| Reemplazo | Para todo $m$, fórmula de $m+2$ variables, parámetros y $A$, si cada $x\in A$ tiene un único $y$ relacionado, existe el conjunto de todos y solo los valores. Se añaden $x,y$ por ese orden. |
| Elección | Cada familia de conjuntos no vacíos tiene un grafo funcional con dominio exactamente esa familia, cuyo valor en cada miembro pertenece a él. |

Los dos esquemas varían sobre fórmulas estándar con **cualquier** número de parámetros. Al conectar con otra presentación de ZF, [Entrada](lean/Enlace/Entrada.lean) y [EntradaZF](lean/Enlace/EntradaZF.lean) pasan por definibilidad y colección. [Salida](lean/Enlace/Salida.lean) y [SalidaZF](lean/Enlace/SalidaZF.lean) vuelven a estas cláusulas sobre el mismo dominio, incluidos el selector, separación y reemplazo. [Relectura](lean/Enlace/Relectura.lean) trata la expansión pura de sentencias cerradas. No se importa una nueva regla de deducción ni una verdad de todas las fórmulas dentro del modelo.

## 5. Q en una estructura arbitraria

[Controls.lean](lean/FirstOrder/Controls.lean) proporciona predicados semánticos sobre $E$. [`Internal.q_iff`](lean/Certificado/Interna.lean) identifica la realización de `Erdos1167.FO.Q` con la siguiente lectura. No se suponen axiomas de teoría de conjuntos para desplegarla. Sí se utilizan al justificar los cambios de presentación matemática.

- $w$ representa el menor conjunto inductivo, $r\in w$ contiene dos elementos distintos, $t$ es su sucesor $r\cup\{r\}$. Se cuantifica sobre **todos** ellos. $r$ puede ser no estándar.
- $L$ es cualquier elemento que admite una inyección desde $w$. El conjunto $I$ de colores tiene dos miembros distintos. $k$ es un grafo funcional con dominio exactamente $I$. Para toda arista $(i,b)$ de $k$ hay una inyección de $t$ en $b$. Una arista usa pares de Kuratowski.
- $P$ es la potencia de $L$ en $D$. La condición final para todos estos parámetros es que la flecha en $P,t,I,k$ con el comparador `Le1` implica la flecha en $L,r,I,k$ con `Le`.
- Una flecha en $X,d$ cuantifica sobre todo $F\in D$ que colorea los $s\subseteq X$ de tamaño $d$. El tamaño del argumento se reconoce mediante **una biyección en la estructura**. Para cada tal $s$ hay un $i\in I$ y, para todo $j$, una arista $(s,j)$ de $F$ si y solo si $j=i$. No importan los pares que no se consultan. Se exigen un $i\in I$, el correspondiente $b$ de $k$ y un $Y\subseteq X$ admisible tales que cada $s\subseteq Y$ de ese tamaño tenga la arista $(s,i)$. La función restringida a su dominio pertinente se recupera por separación.
- `Le(b,Y)` pide una inyección. `Le1(b,Y)` pide una inyección y un elemento de $Y$ fuera de la imagen. Se pueden usar ese punto y el rango para formar una copia exacta de $b$ más uno. El comparador superior funciona también para $b$ infinito. El tamaño de $P$ se obtiene internamente, nunca enumerando todas las partes externas del dominio.

**Las tres comprobaciones no son intercambiables.** [Reading.lean](lean/FirstOrder/Reading.lean) prueba `Erdos1167.FO.realize_Q_iff_statement` en `ZFSet.{u}`, incluida la recodificación de índices por ordinales, los tamaños y el transporte de coloraciones. En un modelo arbitrario se usa la fórmula anterior con sus conjuntos codificados. Para el modelo positivo construido hay además una prueba de que $\omega$ es estándar y [`Puente.Reading.faithful`](lean/Certificado/Particion.lean) permite recorrer los exponentes por naturales externos. En la rama negativa se instancia el universal en los numerales dos y tres. Se usa **todo** el $\omega$ del modelo para los índices, incluidos los no estándar si los hay. El tamaño en todo índice distinto de cero es el numeral tres.

### Convención de codificación interna

En [Puente](lean/vendor/Puente/) y [Certificado](lean/Certificado/), `Cod M A` codifica los elementos de $A$ en $M$, y `Small M A` asegura que la imagen completa es un conjunto del modelo. `Df M f` expresa definibilidad con parámetros. `Fn M A B` empaqueta funciones definibles y permite recuperar su grafo. En dominios codificados pequeños se pasa entre función y conjunto interno por los esquemas de $T$. Un subconjunto o función externa arbitraria no se admite por ese solo hecho. Las pruebas de totalidad, unicidad y de que los grafos están en el modelo son parte del argumento.

La ordenación `IWO` admite mínimos de partes internas no vacías. La buena fundación externa es una hipótesis diferente, identificada con `Founded` donde se usa. La cofinalidad en `Ic` se computa mediante funciones del modelo. Numerabilidad externa del modelo no implica cofinalidad interna numerable de sus ordinales. La construcción negativa completa conserva esta distinción, incluidos los nombres de funciones y el significado de tallo finito.

## 6. SC y su alcance local

La sentencia [SC](lean/Certificado/Sentencia.lean) pertenece a la misma sintaxis que $Q$. Pide $K,w$ con $w$ el menor inductivo y sin inyección de $K$ en $w$. Para **todo** conjunto $X$ pide $P=\mathcal P(X)$ y un objeto $U$ con las cinco propiedades siguientes. Las comparaciones utilizan $\kappa=\lvert K\rvert$ y elección en $T$. No se obliga a $K$ a ser una representación particular del ordinal inicial.

1. $U$ es un ultrafiltro propio sobre $P$. Contiene $P$, sus miembros son partes no vacías de $P$, es creciente dentro de $P$ y dos miembros tienen un refinamiento común en $U$. Para cada parte de $P$, esta pertenece a $U$ o algún miembro de $U$ es disjunto de ella.
2. Si $A\subseteq U$ y no hay inyección $K\to A$, hay un miembro de $U$ contenido en cada miembro de $A$. Esto equivale a completitud para familias indexadas por un conjunto de tamaño **menor** que $\kappa$.
3. Algún miembro de $U$ consta de $x\subseteq X$ sin inyección $K\to x$. Por monotonía, $\mathcal P_\kappa(X)$ tiene medida uno.
4. Para cada $a\in X$, los $x$ que lo contienen tienen medida uno.
5. Cada función $f:X\to U$ admite un miembro de $U$ contenido en su intersección diagonal. Para $x$ en ese miembro se requiere $x\in f(a)$ siempre que $a\in x$.

Todos los conjuntos, inyecciones, funciones y testigos se cuantifican en la estructura, con la negación de la inyección $K\to w$ para excluir todo cardinal numerable. La normalidad recorre todas las familias internas y la completitud no se limita a sucesiones del metanivel. `Internal.sc_iff` no exige buena fundación. La fórmula no menciona $Q$, consistencia, extensiones ni preservación.

**Comparación de soportes.** Tomar la traza de $U$ en $\mathcal P_\kappa(X)$ conserva las cinco condiciones pertinentes. A la inversa se empuja el ultrafiltro de la parte pequeña por la inclusión. Se transportan las intersecciones, las fibras por punto y las diagonales. Para dominios de tamaño menor se transporta por restricción a una copia, a partir de un mismo soporte de tamaño suficiente. [Medidas](lean/Certificado/Medidas.lean) y [Soporte](lean/Certificado/Soporte.lean) demuestran ambas direcciones. En `ZFSet.{u}`, `Measure.supercompact_iff` equivale a $\exists\kappa:\mathrm{Cardinal}^{u},\ \kappa.\mathrm{IsSupercompact}$, que exige $\aleph_0<\kappa$ y las medidas sobre las partes pequeñas de cada ordinal inicial de cardinal $\rho\ge\kappa$. Las definiciones de comparación están en [MedidaInterfaz](lean/Certificado/MedidaInterfaz.lean).

En la prueba interna [`internal_super`](lean/Certificado/Extraccion.lean) alimenta la preparación. Tras el paso de Cohen, `PartialSC k r` exige los soportes del modelo **nuevo** hasta el tamaño interno $r$ para un único $k$. En el argumento final basta obtener una medida local en la cota que se menciona en cada aplicación, además de la inaccesibilidad correspondiente. [ControlSingular](lean/Certificado/ControlSingular.lean) y [ControlMagidor](lean/Certificado/ControlMagidor.lean) registran esos enlaces. La sentencia de partida no los presupone. La comparación anterior con la cota del artículo en [`one_support_suffices`](lean/Certificado/Soporte.lean) es una comprobación de la vía ambiente y no une por sí sola dos testigos existenciales.

## 7. GCH y las formas de cuadrado

En la prueba, GCH interna es $\forall k\ (\omega^M\le k\Rightarrow k.\mathrm{exp}=k.\mathrm{succ})$. Aquí $k$ varía sobre `Ic M`, `exp` mide las partes presentes en $M$, y `succ` es el sucesor **cardinal** en la misma estructura. En el modelo interior la potencia se restringe a las partes de ese modelo. [Continuo](lean/Enlace/Continuo.lean) lleva el cálculo de potencia y de Hartogs a esta igualdad.

La formulación [`Textbook.JensenSquare`](lean/FirstOrder/Textbook.lean) usa todos los ordinales límite $\alpha<\kappa^+$, con $\kappa^+$ leído como su ordinal inicial. Pide $C_\alpha\subset\alpha$ cerrado y cofinal, coherencia $C_\beta=C_\alpha\cap\beta$ en todo punto límite $\beta<\alpha$, y tipo de orden $<\kappa$ cuando $\operatorname{cf}\alpha<\kappa$. El tipo de orden se compara en un universo común por `Ordinal.lift`. Si $\kappa$ es singular, la cofinalidad de un límite inferior a $\kappa^+$ es regular y a lo sumo $\kappa$, luego estrictamente menor. No basta sustituir la cota de tipo de orden por cardinalidad $\le\kappa$. El tipo $\kappa+1$ ordinal ya muestra la pérdida.

[`Cardinal.HasSquare`](lean/Certificado/Interfaz.lean) impone condiciones para $\kappa<\alpha<\kappa^+$ y permite tipo de orden $\le\kappa$. [Cuadrado](lean/Certificado/Cuadrado.lean), [Rangos](lean/Certificado/Rangos.lean) y [Adelgazamiento](lean/Certificado/Adelgazamiento.lean) extienden las filas inferiores y adelgazan las de longitud crítica de forma coherente en un singular. Esto prueba el adaptador de la biblioteca ambiente. La prueba principal importa la construcción interna, no un supuesto ambiente $V=L$.

El principio empleado en [Clubes](lean/Certificado/Clubes.lean) es más específico en su consumo. Para cada $t<k^+$ da una fila cofinal hacia $t$, de puntos menores, cerrada y coherente en acumulaciones. Cada corte de la fila en $x<t$ tiene cardinal $<k$. En cero puede usarse la fila vacía y en sucesores el predecesor. La cota interna de tipo de orden $\le k$ en límites basta para esos cortes. [`Enlace.walks`](lean/Enlace/Clubes.lean) suministra el principio. [`Walk.exceptional`](lean/Certificado/Caminatas.lean) consume en su caso decisivo un singular cuya cofinalidad es sucesor de otro singular. No se postula por separado la inexistencia de un hilo.

## 8. Últimas inferencias y alcance

- [Positiva](lean/Enlace/Positiva.lean) aplica `positive_of_nsu` a `Walk.nsu`. Se obtiene en la metateoría de Lean una estructura bien fundada mediante [GroundModels](lean/vendor/OAI/SetTheory/PartitionConsistency/Logic/GroundModels.lean) y [BienFundado](lean/Enlace/BienFundado.lean). La buena fundación se conserva al restringir al modelo constructible. En [Nucleo](lean/Enlace/Nucleo.lean) se obtiene allí el paquete de aritmética y clubes. Así se demuestra directamente `positive_consistency`. El corolario con premisa $\operatorname{Con}(T)$ la acepta y no necesita usarla. No se infiere un modelo transitivo a partir de mera consistencia.
- [Negativa](lean/Certificado/Negativa.lean) toma una estructura cualquiera de las que da completitud para $T+SC$. [`Puente.counterexample`](lean/Certificado/Contraejemplo.lean) produce una sola extensión con las dos relaciones y el mismo representante $L$. `Reading.fails` usa los numerales, el grafo de objetivos y la potencia de $L$ de esa extensión. `Internal.negative_world.mpr` convierte ese modelo de $T+\neg Q$ en consistencia sintáctica.
- [Conclusion](lean/Enlace/Conclusion.lean) debilita la consistencia por inclusión, aplica las dos implicaciones y usa `assemble`. Si $T$ demostrase $Q$, al añadir $\neg Q$ habría absurdo. Si demostrase $\neg Q$, al añadir $Q$ lo habría igualmente. Cada imposibilidad usa el signo contrario. La no refutabilidad se obtiene ya del signo positivo.
- [ControlPositivo](lean/Enlace/ControlPositivo.lean) y [ControlFinal](lean/Enlace/ControlFinal.lean) escriben las uniones y la cuantificación sobre contextos. [Check](lean/Check.lean) y [Signatures](lean/Signatures.lean) exponen los tipos y los axiomas. No hay instancia de existencia de un modelo entre los parámetros exteriores de los cinco resultados.

La metateoría comprueba implicaciones sobre sintaxis de primer orden. No se ha certificado una transformación primitiva recursiva de códigos en aritmética débil, una consistencia incondicional de $T+SC$, una prueba de $Q$ desde $T$, ni la independencia de la proposición nativa como constante de Lean.

## 9. Dos sentencias más débiles para la rama negativa

Para evitar dos lecturas de $\beth$, escribo $\theta_0(\kappa)=\kappa$ y $\theta_{i+1}(\kappa)=2^{\theta_i(\kappa)}$. La iteración empieza en el representante de la cardinalidad crítica. Su punto de partida no es $\aleph_0$. Conservo en todas las fórmulas la definición de ultrafiltro normal fino y la falta de inyección de $K$ en el menor inductivo de la sección 6.

- **Un soporte de límite fuerte.** La [sentencia `Local.Hyp`](lean/Fragmento/Sentencia.lean), designada por $B$ en el artículo, pide $K,w,X$. Además de las cláusulas de no numerabilidad de $K$, exige que $X$ no se inyecte en $K$. Para todo $Y$ en el que $X$ no se inyecte, exige un conjunto potencia de $Y$ en el que $X$ tampoco se inyecte. Por elección equivale a ser $|X|$ límite fuerte. Finalmente exige el conjunto potencia de $X$ y **una** medida como la anterior en ese conjunto. [`Local.faithful`](lean/Fragmento/Lectura.lean) en `ZFSet.{u}` obtiene exactamente $\exists\kappa,\delta\ (\aleph_0<\kappa<\delta\land\delta\text{ límite fuerte}\land\kappa\text{ es }\delta\text{-supercompacto})$. En la estructura interna se puede tomar el primer límite fuerte por encima de $\kappa$, calculado hasta el $\omega$ de esa estructura. [`Bound.least`](lean/Fragmento/Lectura.lean) y `least_iff` justifican el paso.
- **Un soporte de altura finita.** La [sentencia `Finite.Degree n`](lean/Fragmento/Grado.lean), escrita $D_n$, cuantifica $K,w$ y aplica `layers n` al par $(K,K)$. En el paso recursivo toma la potencia de la **segunda** variable y conserva la primera. En cero pide `oneMeasure` para el par final. Por tanto los $n$ niveles fijan $X=\mathcal P^n(K)$, y la potencia que aparece **dentro** de `oneMeasure` solo da el dominio del ultrafiltro en $\mathcal P(X)$. No aumenta en uno la altura exigida de supercompacidad. El caso $n=0$ también está definido.

Los dos argumentos de fidelidad de $D_n$ son los siguientes.

1. [`Finite.faithful`](lean/Fragmento/Equivalencia.lean) en `ZFSet.{u}` da exactamente $\exists\kappa:\mathrm{Cardinal}^{u}\ (\aleph_0<\kappa\land\mathrm{IsLambdaSupercompact}(\kappa,\theta_n(\kappa)))$. El [consumidor `degreeReading`](lean/Fragmento/Control.lean) escribe en el tipo la iteración de $x\mapsto 2^x$.
2. `Finite.read` en cualquier `SetModel M` da $\exists k:\mathrm{Ic}(M),\ \mathrm{PartialSC}(k,k.\mathrm{tower}(n))$. El [consumidor `degreeModel`](lean/Fragmento/Control.lean) escribe la no numerabilidad y cuantifica sobre cada tipo codificado y pequeño para $M$ con cardinal interno a lo sumo la cota. [`realize_support`](lean/Fragmento/Regreso.lean) traduce en ambos sentidos entre la medida del cálculo interno y un objeto de $M$. Las medidas para conjuntos menores se obtienen proyectando la misma medida. El recíproco usa la instancia del conjunto potencia iterado.

El entero $n$ indexa una familia de fórmulas finitas de la metateoría. Ninguna de sus instancias afirma que las medidas se conserven al forzar. Tampoco se sustituye el cuantificador interno universal de $SC$ por la conjunción, desde fuera, de todos los $D_n$.

## 10. Alcance simultáneo en el último modelo

[`Finite.profile d`](lean/Fragmento/Final.lean) usa $17\le d$ y $\operatorname{Con}(T+D_{d+1})$ para producir un dominio numerable con estructura de $T$ en el que se cumple [`Profile False d`](lean/Fragmento/Perfil.lean). Todas las siguientes propiedades utilizan los **mismos** $M,\lambda,\mu$. La numerabilidad, en cambio, se afirma fuera de $M$.

$$
\begin{gathered}
  2^{\aleph_0}<\mu<\lambda,\quad
  \operatorname{cf}(\mu)=\omega,\quad 2^\mu=\mu^+,\quad
  \operatorname{cf}(\lambda)=\mu^+,\quad
  \lambda^{+d}\le 2^\lambda,\\
  \mu,\lambda\text{ singulares de límite fuerte},\qquad
  \lambda\nrightarrow(\lambda,(3)_\omega)^2,\quad
  2^\lambda\rightarrow(\lambda,(4)_\omega)^3 .
\end{gathered}
$$

Aquí $\lambda^{+d}$ itera el sucesor cardinal. Se calcula también el tamaño exacto de la última potencia por comparación con el cardinal de los sitios de Cohen, trasladado a través de las extensiones. Esa comparación no afirma $2^\lambda=\lambda^{+d}$.

[`NoPairs`](lean/Certificado/ParesMag.lean) usa una función interna sobre pares en orden creciente. Impide los triángulos del mismo color distinto de cero y proporciona una arista no nula en cada conjunto interno de tamaño al menos $\lambda$. [`Triples`](lean/Certificado/TernasMag.lean) considera toda función interna simétrica sobre ternas y, a falta de cuatro puntos de un color no nulo, produce un conjunto interno homogéneo de color cero de tamaño al menos $\lambda$. Se aplica sobre un tipo de cardinal exactamente $2^\lambda$. Para la aplicación a $Q$ basta una inyección de ese tipo en el conjunto potencia. Se recorta al tamaño exacto y se devuelve a la formulación con subconjuntos, como se explica en la sección 5.

El parámetro `b` de `Profile` tiene tipo `Prop`. `Above b λ` significa que de `b` se puede obtener un supercompacto superior a $\lambda$. Con `False` no impone una restricción y tampoco afirma inexistencia. [`Finite.profile_high`](lean/Fragmento/Reunion.lean) produce `Profile True d` desde $\operatorname{Con}(T+SC)$ para cada $d\ge17$, reflejando el grado requerido por debajo de un supercompacto y conservando el mayor durante el forcing. El modelo puede depender de $d$.

[`CHall`](lean/Enlace/Constructible.lean) es la internalización de la sentencia GCH con el convenio de pares de Kuratowski. `power_read` identifica su satisfacción con la definición de GCH del modelo. [`continuum`](lean/Enlace/Continuo.lean) obtiene la igualdad que contradice la cota con $d\ge2$. Por eso `no_gch` y `retained` niegan **GCH** en la teoría final. No se afirma la negación de CH en $\aleph_0$. La segunda conclusión retiene $SC$ y excluye una prueba de $Q$ en $T+SC$ si esta teoría es consistente. No proporciona el otro signo de la independencia sobre esa base.

## 11. Comparación de hipótesis y límites lógicos

[`Finite.from_supercompact` y `from_limit`](lean/Fragmento/Final.lean) proporcionan la implicación de consistencia hacia cada grado fijo. En el sentido adicional, [`separation`](lean/Fragmento/Separacion.lean) y [`separate_degrees`](lean/Fragmento/Escalon.lean) demuestran, para $e\ge n+3$ en la segunda expresión,

$$
\begin{aligned}
\operatorname{Con}(T+D_n)&\Rightarrow\operatorname{Con}(T+D_n+\neg B+\neg SC),\\
\operatorname{Con}(T+D_n)&\Rightarrow\operatorname{Con}(T+D_n+\neg D_e).
\end{aligned}
$$

El segundo corte no compara grados vecinos. Estas expresiones se refieren a teorías concretas, no a la imposibilidad de demostrar en aritmética que una consistencia implique otra. La discusión de esa comparación adicional en el artículo se da por separado en papel bajo convenciones efectivas explícitas. Ninguno de los dos razonamientos da una cota **inferior** para $\operatorname{Con}(T+\neg Q)$.

