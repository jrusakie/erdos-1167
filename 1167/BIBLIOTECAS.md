# Qué se reutilizó y dónde cambia el tipo matemático

La prueba final usa Lean 4.34.1. La comprobación de la interfaz de Formal Conjectures se ejecuta en otro proyecto con 4.36.0. Las pruebas nativas comparativas en 4.36.0 y 4.37.0 viven fuera de esa cadena. El principio que decide la integración es si el resultado funciona en la estructura de pertenencia que entrega la completitud para la teoría objeto.

## Cómo consultar las dos matrices

- La [tabla de ensayos nativos](evidence/ensayos/matriz.tsv) contiene 50 declaraciones y las [huellas de las cuatro ejecuciones](evidence/ensayos/huellas.tsv). Cada fila da repositorio, revisión, licencia del código de la biblioteca principal, versiones, nombre cualificado, parámetros de universo, tipo elaborado completo, axiomas transitivos impresos, modelo, premisas, coste del enlace y líneas del registro. Las once declaraciones de `Compare436`, `Compare437` y `TestIC` pertenecen a los diagnósticos de este expediente. La revisión de esas filas fija la biblioteca probada. El tipo es lo que imprimió `#check @` con universos, incluidas sus abreviaturas de impresión. En el registro solo se ha sustituido la línea del espacio de disco por `[disk usage omitted]`.
- La [tabla de integración](evidence/ensayos/integracion.tsv) identifica los lemas cargados en el entorno de la prueba, incluido el puerto de los resultados externos. Para comprobar qué uso fue efectivo, búsquese el nombre en [los nodos](logs/graph/nodes.tsv) y consúltese la máscara de las cinco conclusiones o la ruta desde otra raíz. El [cotejo de catorce implicaciones](evidence/alcance.tsv) incluye también los dos resultados conjuntos mejorados. Véanse [la extracción y el lector de rutas](DEPENDENCIAS.md). En las 245 filas de integración, el número de parámetros de universo procede del entorno compilado. El tipo se toma de `#check @` y la marca de integración depende de la alcanzabilidad. Una URL relativa y la revisión local `21c75f8e` identifican código de esta entrega. Las versiones de origen y las ocho definiciones extraídas de formal-papers se registran aparte.
- **Localizado** significa que se inspeccionó la fuente. **Compilado** exige cargar el resultado y verificar su tipo y sus axiomas. **Adaptador probado** exige un término de enlace. **Integrado** exige una ruta de dependencia de la conclusión indicada. El coste estimado es de adaptación matemática y distingue una conversión de notaciones, un lema de transferencia y una interpretación de un lenguaje entero. Los ensayos de comparación no se atribuyen a los cuatro núcleos del certificado.

## Fuentes y revisiones

| Proyecto fijado | Entorno de origen | Alcance del uso |
|---|---|---|
| [Erdős 1167, 092f3818](https://github.com/jrusakie/erdos-1167/tree/092f3818bfd7bc0543532812620abf56ee525f65) | 4.34.1 | Lógica OAI, resultados de partición, fidelidad, controles y comprobadores. Se incluye [el cambio respecto a la base](evidence/changes-092f3818.patch). |
| [Erdős 1176, aebbeadb](https://github.com/jrusakie/erdos-1176/tree/aebbeadb3e40f85d37f23c5462c4382b608ce089/lean/Puente) | 4.34.1 | [28 módulos de Puente](evidence/puente.tsv). Se conserva una sola copia de OAI. [Diferencias](evidence/changes-1176.patch). |
| [formal-papers, 6dd67a89](https://github.com/google-deepmind/formal-papers/tree/6dd67a89b48d42cb9023f599d9554b65ef5cd032/PaperLib/SetTheory) | 4.37.0 | [Comparaciones](evidence/ensayos/PaperLib.lean), [salida](evidence/ensayos/PaperLib.log) y [ocho definiciones iguales](evidence/interfaces.tsv). |
| [zfc-forcing-lean, 4839a99f](https://github.com/xccElephant/zfc-forcing-lean/tree/4839a99fe7b0afa2ac5d9332e8f09bc7f34e6d0b) | 4.36.0 | [Dos aplicaciones](evidence/ensayos/Xiang.lean) y [salida](evidence/ensayos/Xiang.log). |
| [strong-compactness-continuum, cde42dae](https://github.com/SerafimBatzoglou/strong-compactness-continuum/tree/cde42dae938cabeb8c3e8c31a8f0097e1f3fb77d) | 4.36.0 | [Comparación de completitud y consecuencias](evidence/ensayos/Propagation.lean) y [salida](evidence/ensayos/Propagation.log). |
| [InfinitaryCombinatorics, eea0fcdd](https://github.com/EgoFakeFantasy/InfinitaryCombinatorics/tree/eea0fcdd451ca92872409ec69bb4d41f6d5fe119) | 4.36.0 | [Interfaz nativa](evidence/ensayos/Infinitary.lean) y [salida](evidence/ensayos/Infinitary.log). Se integra el antecedente común del [desarrollo de Jensen](https://github.com/EgoFakeFantasy/InfinitaryCombinatorics/tree/eea0fcdd451ca92872409ec69bb4d41f6d5fe119/Jensen) mediante una dependencia separada. |
| [YesMetaZFC, fdf328e5](https://github.com/lanxinge/YesMetaZFC/tree/fdf328e5e071457225cbe981b98f7091b7e341b5) | 4.36.0, sin Mathlib | Estructuras, esquemas, modelo interno y GCH. Se usa la revisión fijada por el proyecto de Jensen. Una consulta posterior encontró [9888711a](https://github.com/lanxinge/YesMetaZFC/tree/9888711a84ac03fcbe77abef55266ea4032007c0). No se presupone que sus binarios o interfaces sean intercambiables. |

Los manifiestos de [4.34.1](lean/lake-manifest.json) y [4.36.0](bridge/lake-manifest.json) identifican Mathlib y las dependencias auxiliares. Los otros tres ensayos de 4.36.0 usan la misma revisión de Mathlib que el puente. En 4.37.0 se usaron [Mathlib b19a33db](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a) y la revisión `8da081f38942c3b2b4930ac863f772106d6ef9d8` de TauCeti fijada en el [manifiesto de formal-papers](https://github.com/google-deepmind/formal-papers/blob/6dd67a89b48d42cb9023f599d9554b65ef5cd032/lake-manifest.json).


## Qué permitió formal-papers

La comparación se hizo en el [árbol de teoría de conjuntos](https://github.com/google-deepmind/formal-papers/tree/6dd67a89b48d42cb9023f599d9554b65ef5cd032/PaperLib/SetTheory). Se compiló la clausura de los archivos que importan los ensayos, no la colección completa de artículos.

1. **Cuadrado.** `JensenSquare` da `ZFSet.hasSquare_of_constructibleClass_eq_univ_aux` para el universo que satisface la hipótesis de constructibilidad. [Interfaz](lean/Certificado/Interfaz.lean) conserva la definición, incluida la restricción inferior estricta de su dominio. [Cuadrado](lean/Certificado/Cuadrado.lean) prolonga la sucesión por debajo de ese corte y recorta los clubes superiores para que la coherencia no lo atraviese. [Rangos](lean/Certificado/Rangos.lean) y [Adelgazamiento](lean/Certificado/Adelgazamiento.lean) obtienen `Erdos1167.Certificate.Squares.jensen_of_hasSquare` para todo singular. La cota es de **tipo de orden**. Se usa un club de índices de tamaño menor que el cardinal singular y se preservan los segmentos iniciales coherentes. Esto resuelve exactamente la comparación con `Textbook.JensenSquare`. La prueba de consistencia utiliza su propia transferencia interna.
2. **Potencias.** `JensenGCH` da `SatisfiesGCH constructibleClass`. `Compare437.powers` expone la biyección calculada en la clase. Hace falta leer el sucesor de esa misma clase. No se puede insertar como codominio el sucesor de un modelo mayor sin una comparación. El certificado aplica [`power_read`](lean/Enlace/Constructible.lean) y [`continuum`](lean/Enlace/Continuo.lean) al modelo que acaba de construir.
3. **Medidas.** [MedidaInterfaz](lean/Certificado/MedidaInterfaz.lean) conserva las definiciones de `LargeCardinals` y `Supercompact`. [Soporte](lean/Certificado/Soporte.lean) compara completitud por colecciones y por índices, pasa al subtipo de conjuntos pequeños y proyecta una sola medida. `local_iff` requiere $\aleph_0<|L|\le\rho$. `supercompact_iff` identifica la lectura ambiente de la sentencia entera. Este cotejo no añade a la prueba un cardinal ambiente.
4. **Modelos y ultrapoderes.** `ModelZFC`, `ModelSupercompact`, `ModelForcing/Supercompact`, `ModelEmbedding`, `ModelMeasure`, `ModelUltrapower` y `ModelFactor` trabajan con clases de conjuntos y sus hipótesis de modelo. Las pruebas nativas comprueban entre otras cosas regularidad interna, la cota fuerte para potencias, proyección, colapso, cierre por tamaño de la clausura transitiva y factorización. La existencia de un modelo numerable de la teoría objeto por completitud no da una identificación con una clase transitiva. El desarrollo interno construye solo los colapsos locales necesarios usando la buena fundación que el modelo reconoce para los predicados definibles.
5. **Laver y Cohen.** `IsZFCModel.exists_laver_function` acredita anticipación. Sigue siendo necesario construir una preparación, factorizarla, levantar una medida y comprobar su normalidad para los selectores nuevos. `CohenForcing` contiene semántica general de forcing débil para el preorden interno dado en una clase transitiva. No fija las asignaciones parciales ni demuestra la clausura y la preservación para nuestros parámetros. [Cohen](lean/Certificado/Cohen.lean), [Accion](lean/Certificado/Accion.lean) y [Normalidad](lean/Certificado/Normalidad.lean) actúan sobre estructuras arbitrarias. En la variante acotada [Cabida](lean/Fragmento/Cabida.lean) basta anticipar las pruebas relevantes para un solo soporte.

Conviene separar las dos afirmaciones siguientes. Las definiciones copiadas conservan el contenido de los archivos citados y sus teoremas de comparación pasan en 4.34.1. Los teoremas originales de 4.37.0 se probaron en 4.37.0. No se ha identificado una declaración de un entorno binario con otra de un entorno diferente.


## Por qué el puerto interno es más corto

[InfinitaryCombinatorics](https://github.com/EgoFakeFantasy/InfinitaryCombinatorics/tree/eea0fcdd451ca92872409ec69bb4d41f6d5fe119/InfinitaryCombinatorics/Constructible) distingue la sentencia de cuadrado en el modelo, su forma en el universo constructible y una conclusión externa. [`TestIC.atSuccessor`](evidence/ensayos/Infinitary.lean) necesita que el sucesor exterior sea el de $L$. `allCase` lo obtiene bajo constructibilidad universal. `gap` comprueba qué sucede si falla el principio exterior. Puede haber un $L$-sucesor estrictamente menor con cuadrado en ese ordinal. Tampoco equivale automáticamente una cota de anchura de la familia a la cota estricta de los tipos de orden en la interfaz del problema.

El enlace toma el resultado [`constructible` de Jensen](https://github.com/EgoFakeFantasy/InfinitaryCombinatorics/blob/eea0fcdd451ca92872409ec69bb4d41f6d5fe119/Jensen/SquareConstructible.lean) directamente en el lenguaje que necesita. La estructura de entrada tiene los esquemas de OAI. [Entrada](lean/Enlace/Entrada.lean) prueba definibilidad con parámetros de las fórmulas del otro lenguaje. [EntradaZF](lean/Enlace/EntradaZF.lean) verifica las instancias de los axiomas, incluso colección. [Salida](lean/Enlace/Salida.lean) y [SalidaZF](lean/Enlace/SalidaZF.lean) prueban la vuelta con renombrado, separación, reemplazo y elección. [Relectura](lean/Enlace/Relectura.lean) y [Constructible](lean/Enlace/Constructible.lean) leen GCH y cuadrado **en la misma estructura**. La hipótesis de que dos sucesores calculados en dos modelos distintos coinciden desaparece del problema.

La primera incompatibilidad al bajar de 4.36.0 a 4.34.1 fue la API de sugerencias `TryThis.isValidTactic` en `Tactic/Balance.lean`. La función [`adapt`](checks/external.py) desactiva el acortamiento opcional de sugerencias. En `DSL/SetTheory/Surface.lean` se deja la reducción del núcleo para el control de clausura. En los encabezamientos inductivos de ZF, ZFC, KP y KPInduction se desarrolla una abreviatura, con la igualdad definicional comprobada en [Todos](lean/Enlace/Todos.lean). El [inventario de ficheros](checks/external.tsv) fija las sumas antes y después. Los esquemas y los enunciados de Jensen se mantienen. El informe de [confianza](CONFIANZA.md) detalla el criterio de revalidación de inductivos.

La [licencia de la biblioteca principal](https://github.com/EgoFakeFantasy/InfinitaryCombinatorics/blob/eea0fcdd451ca92872409ec69bb4d41f6d5fe119/NOTICE) delimita los archivos concedidos. El subdirectorio independiente `Jensen/` queda fuera de esa concesión. El archivo de entrega no contiene sus fuentes, parches equivalentes ni binarios. El verificador lee los objetos de Git de la revisión publicada y construye un árbol de dependencia local separado. El campo Apache-2.0 de las filas nativas de la matriz se refiere exclusivamente a la biblioteca principal. Para las dos filas del subdirectorio Jensen rige esta salvedad.

## Comparaciones de forcing

**Xiang.** La [definición de consistencia](https://github.com/xccElephant/zfc-forcing-lean/blob/4839a99fe7b0afa2ac5d9332e8f09bc7f34e6d0b/Erdos623/Syntax.lean#L417-L425) usa satisfacibilidad. `Compare436.smallModels` la compara con modelos numerables bajo inclusión de ZFC. Se comprobaron también el modelo constructible, la condensación y ZFC en extensiones genéricas. La [formalización de Xiang](https://hexagonmath.org/pdf/2612.00709v1) ofrece una comparación cercana sobre modelos no necesariamente bien fundados externamente. Importar estos resultados exigiría otra traducción del lenguaje de Mathlib, de sus teorías, de los nombres y del cociente. `Compare436.measureFragment` extrae inaccesibilidad y un ultrafiltro normal a partir de medibilidad. Falta la finura sobre todos los puntos del soporte superior requerido. El archivo [LICENSE](https://github.com/xccElephant/zfc-forcing-lean/blob/4839a99fe7b0afa2ac5d9332e8f09bc7f34e6d0b/LICENSE) contiene Apache 2.0 pese a que el índice consultado no identificó la licencia.

**Compacidad fuerte.** El ensayo [Propagation](evidence/ensayos/Propagation.lean) compara las presentaciones de completitud y prueba las consecuencias de supercompacidad por compacidad fuerte. La implicación inversa no se usa. La [licencia](https://github.com/SerafimBatzoglou/strong-compactness-continuum/blob/cde42dae938cabeb8c3e8c31a8f0097e1f3fb77d/LICENSE.md) distingue código y texto. El [artículo sobre el primer medible](https://hexagonmath.org/pdf/2612.06315v1), §7, se examinó por separado. Su paso de realización por un modelo booleano con medidas de base y cotas no proporciona el enlace sintáctico que aquí se requiere. No se atribuye al código de Propagation una reproducción de ese otro artículo. Véase [el examen bibliográfico](BIBLIOGRAFIA.md).


**Puente.** La referencia de #1176 usa las mismas versiones y el subárbol OAI coincide fichero a fichero con el de la base. [`Transfer.shared_theory`](lean/Certificado/Transferencia.lean) comprueba por `rfl` la igualdad de las teorías. Se conservaron los créditos y las condiciones Apache 2.0. El [inventario de los fragmentos](evidence/puente.tsv) incluye los intervalos de líneas utilizados. [Nombres](lean/vendor/Puente/Nombres.lean) resuelve la recursión de igualdad. [Extension](lean/vendor/Puente/Extension.lean) da verdad para la sintaxis ordinaria y ZFC en el cociente. [Traduccion](lean/vendor/Puente/Traduccion.lean) explica el paso a una fórmula interna de forcing. [Conservacion](lean/vendor/Puente/Conservacion.lean) facilita el paso entre nombres y objetos del suelo. La preparación y la conservación de la medida normal sobre el soporte requerido son trabajo adicional.

[ModeloL](lean/vendor/Puente/ModeloL.lean), [Constructible](lean/vendor/Puente/Constructible.lean), [GCH](lean/vendor/Puente/GCH.lean) y [Godel](lean/vendor/Puente/Godel.lean) proporcionan otra interpretación con GCH. Se comprobó [`constructible_interpretation`](lean/Certificado/Transferencia.lean). La construcción conjunta de GCH **y** cuadrado procede de `Enlace`. La distinción evita combinar dos modelos internos para obtener una sola hipótesis conjunta.

Los controles originales de [esquemas](https://github.com/jrusakie/erdos-1176/blob/aebbeadb3e40f85d37f23c5462c4382b608ce089/checks/Esquemas.lean), [semántica](https://github.com/jrusakie/erdos-1176/blob/aebbeadb3e40f85d37f23c5462c4382b608ce089/checks/Semantica.lean) e [interfaz](https://github.com/jrusakie/erdos-1176/blob/aebbeadb3e40f85d37f23c5462c4382b608ce089/lean/Interfaz.lean) orientaron las comparaciones de axiomas, potencia, inyección, GCH, derivación cerrada y combinación de ramas. Se tratan como fuentes leídas. Las pruebas nuevas de [Interna](lean/Certificado/Interna.lean), [Logica](lean/Certificado/Logica.lean) y [ControlFinal](lean/Enlace/ControlFinal.lean) se refieren a las sentencias de #1167.

## Cómo repetir la comparación opcional

Cada una de las cuatro fuentes de [ensayos](evidence/ensayos/) está fuera del directorio `lean/`. En una extracción **separada** de la referencia indicada, use su `lean-toolchain` y su manifiesto. Compile los módulos de las líneas `import` del ensayo con `lake build` y pase a `lake env lean` la ruta absoluta de la fuente de ese ensayo. Para InfinitaryCombinatorics hacen falta también la dependencia de Jensen y la versión de YesMetaZFC fijada arriba. La prueba de PaperLib requiere los módulos concretos, incluso los de ultrapoderes, que figuran al principio de la fuente. En la ejecución de diagnóstico se extrajo su clausura de imports, con 102 archivos PaperLib, y se usó la caché de Mathlib para las dependencias alcanzadas. No se usaron módulos compilados en otra versión de Lean.

Se comparan firmas y dependencias axiomáticas. Pueden cambiar el orden de los avisos o la asignación de nombres a los universos. El comando de [aceptación](REPRODUCE.md) verifica desde fuentes el puerto que entra en los teoremas, con sus adaptadores y los controles negativos. La comparación opcional no forma parte del tiempo ni de la condición de salida del comando.

## Tres argumentos que el impresor ordinario abrevia

El signo `⋯` aparece una vez en los 245 tipos de la tabla de integración y dos veces en las 50 sondas de bibliotecas. El impresor oculta una prueba que indexa un objeto. Para comprobar qué se ha omitido, se leyeron de nuevo esas tres firmas con `pp.proofs true`, nombres completos y universos. Se reproduce la salida de los tres ensayos, cada uno en su versión de Lean y con su propio árbol ya compilado. Los comandos se pueden guardar por separado en un archivo `Tipo.lean` y comprobar con `lake env lean Tipo.lean` en la raíz correspondiente. Para el puerto se usa el directorio de Lean del trabajo de verificación, con sus fuentes externas materializadas. Estas sondas complementan las tablas. No intervienen en el proceso de aceptación.

### L036, constructibilidad interna

El argumento es la prueba de los axiomas de Kripke–Platek a partir de ZF en el mismo modelo. La hipótesis de constructibilidad sigue siendo una sentencia satisfecha por esa estructura.

~~~lean
import YesMetaZFC.SetTheory.InnerModel.GCH.Model
set_option pp.proofs true
set_option pp.universes true
set_option pp.fullNames true
#check @YesMetaZFC.SetTheory.InnerModel.js_gch_l
#print axioms YesMetaZFC.SetTheory.InnerModel.js_gch_l
~~~

~~~text
Lean (version 4.34.1, arm64-apple-darwin24.6.0, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)
@YesMetaZFC.SetTheory.InnerModel.js_gch_l.{u_1} : ∀ {M : YesMetaZFC.SetTheory.Structure.{u_1}}
  (hZF : YesMetaZFC.SetTheory.Structure.Models.{u_1} M YesMetaZFC.SetTheory.ZF),
  YesMetaZFC.SetTheory.Structure.SatisfiesSentence.{u_1} M YesMetaZFC.SetTheory.Axioms.vl_axiom →
    YesMetaZFC.SetTheory.GCH_d.{u_1}
      (YesMetaZFC.SetTheory.InnerModel.kp_pair_l.{u_1} (YesMetaZFC.SetTheory.ZF.modelsKP.{u_1} hZF))
'YesMetaZFC.SetTheory.InnerModel.js_gch_l' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
~~~

### Ensayo de condensación de Xiang

La separación sobre T usa la prueba de definibilidad de la clase de los ordinales. La transitividad y la satisfacción de las tres sentencias continúan como premisas visibles.

~~~lean
import Erdos623.Constructible.Condensation
set_option pp.proofs true
set_option pp.universes true
set_option pp.fullNames true
#check @Erdos623.Constructible.condensation_L
#print axioms Erdos623.Constructible.condensation_L
~~~

~~~text
Lean (version 4.36.0, arm64-apple-darwin24.6.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)
@Erdos623.Constructible.condensation_L.{u_1} : ∀ {M : Type u_1}
  [inst : FirstOrder.Language.Structure.{0, 0, u_1} Erdos623.L_ZFC M]
  [hM : FirstOrder.Language.Theory.Model.{0, 0, u_1} M Erdos623.L_ZFC.ZFC] {T : M},
  Erdos623.Model.IsTransitiveM.{u_1} T →
    Erdos623.Constructible.realizeInM.{u_1} T Erdos623.Constructible.σ_L_ex Fin.elim0.{u_1 + 1} →
      Erdos623.Constructible.realizeInM.{u_1} T Erdos623.Constructible.σ_VeqL Fin.elim0.{u_1 + 1} →
        Erdos623.Constructible.realizeInM.{u_1} T Erdos623.Constructible.σ_succ Fin.elim0.{u_1 + 1} →
          have γ := Erdos623.Model.sepM.{u_1} T Erdos623.Model.def1_isOrdinalM.{u_1};
          Erdos623.Model.IsOrdinalM.{u_1} γ ∧
            ((∃ x, Erdos623.L_ZFC.Mem.{u_1} x T) → Erdos623.Model.IsLimitOrdM.{u_1} γ) ∧
              Eq.{u_1 + 1} T (Erdos623.Constructible.L_M.{u_1} γ) ∧
                ∀ (a b : M),
                  Erdos623.L_ZFC.Mem.{u_1} a T →
                    Erdos623.L_ZFC.Mem.{u_1} b T →
                      (Erdos623.Constructible.realizeInM.{u_1} T Erdos623.Constructible.ltLF
                          (Matrix.vecCons.{u_1} a (Matrix.vecCons.{u_1} b Matrix.vecEmpty.{u_1})) ↔
                        Erdos623.Constructible.LtL.{u_1} a b)
'Erdos623.Constructible.condensation_L' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
~~~

### Ensayo de verdad de formal-papers

La pertenencia al subtipo de la extensión se prueba tomando el nombre original como testigo. El modelo, el orden y el filtro genérico se conservan explícitamente como hipótesis.

~~~lean
import PaperLib.SetTheory.IteratedProperForcing.CohenForcing
set_option pp.proofs true
set_option pp.universes true
set_option pp.fullNames true
#check @ZFClass.forces_formula_truth_iff
#print axioms ZFClass.forces_formula_truth_iff
~~~

~~~text
Lean (version 4.37.0, arm64-apple-darwin24.6.0, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release)
@ZFClass.forces_formula_truth_iff.{u_1,
    u_2} : ∀ {M : ZFClass.{u_1}},
  ZFClass.IsZFModel.{u_1} M →
    ∀ {pSet leSet one : ZFSet.{u_1}},
      ZFSet.IsZFForcingPoset.{u_1} pSet leSet one →
        Membership.mem.{u_1 + 1, u_1 + 1} M pSet →
          Membership.mem.{u_1 + 1, u_1 + 1} M leSet →
            ∀ {G : Set.{u_1 + 1} ZFSet.{u_1}},
              ZFClass.IsGenericFilter.{u_1} M pSet leSet one G →
                ∀ {α : Type u_2} (v : α → ↑M) (φ : FirstOrder.Language.Formula.{0, 0, u_2} FirstOrder.Language.set α),
                  (FirstOrder.Language.Formula.Realize.{0, 0, u_1 + 1, u_2} φ fun a =>
                      Subtype.mk.{u_1 + 2} (ZFSet.nameVal.{u_1} G ↑(v a))
                        (Exists.intro.{u_1 + 2} ↑(v a) ⟨Subtype.property.{u_1 + 2} (v a), rfl.{u_1 + 2}⟩)) ↔
                    ∃ p,
                      Membership.mem.{u_1 + 1, u_1 + 1} G p ∧
                        ZFClass.PfaForces.{u_1, u_2} M pSet leSet p φ (fun a => ↑(v a)) Inhabited.default.{u_1 + 2}
'ZFClass.forces_formula_truth_iff' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
~~~
