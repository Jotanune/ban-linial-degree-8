# F3 — Alcance del enunciado y de los seis módulos revisados

**VALID_WITH_SCOPE** para la correspondencia de BL.Target y para la corrección editorial de P40 comprobada abajo. **INSUFFICIENT_EVIDENCE** para una demostración completa en Lean. No apareció un contraejemplo admisible. Esta revisión interna por un agente distinto del coordinador no sustituye la revisión externa. El revisor es autor de Reflection.lean, por lo que su examen de ese módulo es autocontrol. Bridge.lean queda fuera del encargo, incluso si aparece en los registros de compilación.

## 1. Contraste del tipo con el problema

En BanLinial.lean, BL.Graph es una matriz a valores naturales con entradas a lo sumo uno, diagonal nula y simetría. Interpretar 1 como arista da exactamente los grafos simples no dirigidos. Recíprocamente un grafo así da su matriz indicadora. Fintype enumera los vértices y DecidableEq permite formar sus conjuntos finitos. Toda colección finita admite esas instancias en matemática clásica. No aparece orden particular de los vértices en la conclusión.

BL.Target cuantifica sobre el tipo de vértices, las instancias y el grafo. Requiere grado total ocho en todo vértice y cardinal al menos 16. Graph.deg suma la fila en el conjunto indicado. Graph.internal exige un conjunto y su complemento, ambos no vacíos por Graph.core, con grado inducido al menos cuatro en cada vértice propio. El complemento garantiza cobertura y disjunción. El uso de conjuntos complementarios no fuerza una bisección. Tampoco se requiere conectividad. La equivalencia con Graph.packing usa una maximización anclada. El score cuenta dos veces cada arista interna, de modo que un cambio de lado con grado propio \(d\le3\) gana \(16-4d>0\) unidades de score.

El primer impedimento para aceptar el cierre formal se ve ya en BanLinial.lean, línea 276. Allí se **define** una proposición. Los seis módulos examinados no contienen una prueba de esa proposición. El registro imprime su definición y los axiomas de algunos lemas. Esa salida no es una lista de axiomas de una prueba de BL.Target.

## 2. Qué necesitaría el cierre formal

* BL.Graph.LeastCore en Extremal.lean minimiza el orden de un lado core entre los óptimos. No minimiza adicionalmente el número de vértices ajustados. Esta distinción importa al aplicar la enumeración P10 con el mínimo global r. BL.Graph.triangleRoot en Triangle.lean sí produce un triángulo con tres contactos por lado y dos restos 3-degenerados. No establece por sí solo sus tamaños y déficits normalizados. En su orden de argumentos el primer resto es \(X\) y el segundo \(H-K\), como \(L_0,L_1\) de A61. Las letras A y B del apartado sobre cruces del artículo se usan en el orden inverso.
* BL.Graph.Maximal expresa máximo de aristas entre conjuntos de igual tamaño. BL.Graph.capBound utiliza explícitamente un máximo de tamaño \(m-2\), la igualdad de déficit en ese máximo y \(D\le\epsilon\). Aquí D es el déficit h del artículo, no el parámetro \(D_*\) de P40. La función Graph.excess vale \(2E\) porque total cuenta incidencias. Se requieren las hipótesis de tamaño para ambos lados, también en las consultas de prueba de una ampliación. El lema forced utiliza la condición correspondiente para el complemento. Las tres desigualdades y sus desigualdades estrictas coinciden con A61 tras duplicar las unidades.
* Falta en estos seis módulos deducir de un contraejemplo arbitrario la reducción de órdenes 16–26 y la de órdenes al menos 27 a \(k=0,\ 0\le h\le\epsilon\) con la meseta exigida. No basta instanciar capBound con hipótesis postuladas. El triángulo se obtiene antes de conocer esa meseta.
* H97.exhausted_sound es una implicación sobre screen y realized. Exige justificar cada rechazo, suministrar un testigo y una realización del hijo para la demanda elegida y verificar que closed devuelve verdadero. El tipo Normalized por sí solo no garantiza que los índices sean distintos, que el índice nuevo sea fresco o que los contactos describan un grafo. Esos invariantes deben provenir de la realización y mantenerse al aplicar take. Los seis módulos no verifican dos ejecuciones cerradas para las raíces de A61 ni un certificado de P10. La lista Lean de opciones no aplica la reducción por simetrías del programa C++. Reutilizar un árbol reducido requiere justificar el paso a representantes, o evaluar en Lean la ramificación sin ese cociente.

En la búsqueda textual sobre los seis módulos no encontré admisiones, axiomas propios ni evaluación nativa usada como prueba. El registro muestra propext, Classical.choice y Quot.sound para los lemas inspeccionados, con un subconjunto para closed_sound. Revisé firmas, definiciones y registros suministrados. No se repitió aquí la compilación completa.

## 3. Discrepancia del artículo y reparación comprobada

En la versión inicial de PAPER/main.tex, líneas 709–710, se atribuía a P40 una cota \(7-p\) para todas las marcas fuera de los padres. La deducción en FINAL_PROOF/Proof.md, P40, «Retroceso de un paso», sólo acota las marcas en \(L\cup R\). Si \(p'=4\), hay \(p-3\) padres marcados y quedan \(8-p\) marcas fuera de los padres. Al menos tres de ellas corresponden a centros de grado siete. Restarlas sí permite acotar las marcas en los vértices de grado seis. Si \(p'\le3\), se marcan al menos \(p-2\) padres, lo que da directamente la cota. El coordinador corrigió el texto a \(L\cup R\) y comprobé el cambio. La estimación posterior para hijos y receptores sólo necesita esta versión. No se detectó una contradicción en P40 a partir de este defecto de exposición.

Contrasté además el enunciado, las tres filas finales, las dos raíces H97, la orientación de las demandas, el caso impar \(h=0\), las tres cotas de anticipación y la distinción entre límite alcanzado y hoja refutada con el suplemento y A61. No encontré otra discrepancia invalidante en esos puntos. Este contraste no recertifica todos los argumentos de incidencia ni los programas.

## Huellas SHA-256 de referencia

| Fichero | SHA-256 |
|---|---|
| LEAN/BanLinial.lean | 2D7703472939FE45347FEFEC13378B8A6C5A62BEBE26D067C47A5026EADBFA66 |
| LEAN/Profile.lean | 6504D6DF3FABBC73FC0871AC9CA8A7996B8F59DDEEE38E87AB0BCC592EF9FB3E |
| LEAN/Extremal.lean | 12AE180ABA4FACC353A0F6B860205E9280AB1F3DB217CB61773FD98C20FC276A |
| LEAN/Triangle.lean | 7E1FA160573B5CBCF8B880FE77B4B3966FDA6D3BF9DA92E5DDCC290A69206219 |
| LEAN/Demands.lean | 7582866BCBD1BEE691AD2F396A87E746F8EDD72CA5ECF2C883282597AC253E15 |
| LEAN/Reflection.lean | E493BE242962FB8E6E20CB71D1B9FCCA82D48FA461F175CD77406B69387A2C02 |
| LEAN/axioms.log | FB7B6FDC5854DD5A14566FD88EBD5094CAB50B8C58E4FC304995A076078A62F9 |
| FINAL_PROOF/Proof.md | E606ADDFC3F25DDC316F39DAE97CF0FFFFB719B7958CD770053B97919783D4A3 |
| AUDIT61.md | A29DB6D7C7F082AF8CBCC31CC2C63B7C048B411552F2023206AADA34F236AA1C |
| PAPER/main.tex antes | 350F0B17056C05CDA8C22148A8CF9E60460FD97F0A9F1C690DFA29469FB5574E |
| PAPER/main.tex tras corrección | 2152EF525E3BB8B23E836D756E0030ED7C1D5169DD5F73EF8C06603C8DFA7486 |

