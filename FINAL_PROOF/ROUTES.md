# Selección de la prueba

La versión extensa queda preservada en candidate.zip. La versión de trabajo es [Proof.md](Proof.md). Los grafos de uso [A60](A60.json) y [A61](A61.json) asignan a cada conclusión sus premisas por secciones y subargumentos. setup representa la hipótesis de contradicción, el anclaje y la cota de masa. result representa la contradicción para todos los órdenes. El script assemble.py comprueba que no hay ciclos ni nodos desconectados. No decide por sí mismo la validez de las aristas. Los grafos incluyen relaciones transitivas y documentan una ruta suficiente. La minimalidad lógica de este inventario no está certificada.

| Ruta | Nodos | Relaciones | Programas C++ específicos | Líneas C++ específicas |
|---|---:|---:|---|---:|
| A60 | 55 | 259 | rigid30, salto61, joint84–87, joint89–90 | 2272 |
| A61 | 37 | 138 | profile97 | 236 |

Los dos inventarios comparten active.cpp y search02.cpp (987 líneas). A60 utiliza además diamond83.py y joint88.py. Los recuentos se refieren a los fuentes congelados y excluyen verificadores de contraste. La ventaja de A61 radica en verificar una sola familia de estados después de P40. No se afirma que examine menos nodos.

## Interfaces de la reducción

* P10 usa el marco óptimo y el desempate global. La cota de árboles usada en 25–26 se demuestra allí a partir de P9. P12 no es una premisa circular de P10.
* De P8 basta el recuento entrópico de recorridos sin retroceso, de P9 las afirmaciones válidas sobre activación y tamaños. P19 sólo necesita el marco exacto de P16. P27 excluye expresamente una dependencia de P26.
* P10 deja n al menos 27. P16 y P20 tratan el intervalo 27–36 donde no procede usar P32. P22–P29 y P32 controlan los órdenes superiores. P36–P40 descartan las tres filas con D igual a dos. La tabla restante aparece al final de P40.
* En A60 P30 se usa en P42 en la rama impar. La rama par toma el recuento local de P30 con los parámetros de P42. P45 sólo aporta una ampliación, P53–54 usan P46 sin P47–52. P70 aporta testigos y tablas locales. De P72 se usa la redistribución, sin P73. P75 aporta un cambio de máximo y P81 la rueda. La dependencia de P81 respecto a P43 y P54 sólo se aplica a la parte impar de P81. P87 toma los argumentos locales de P83 y P85, sin presuponer la conclusión impar. La separación de estas interfaces es indispensable para interpretar el grafo agregado.
* En A61 P6 da la raíz triangular. P40 fija los parámetros y P10 garantiza \(m\ge14-\epsilon\). P1–P2 dan directamente \(h(m-2)=h(m)\) y el límite de exceso. En esta versión la prueba local, también formalizada como flatTwo, evita invocar P16 para esa igualdad. Se conserva P16 en el resto de la reducción. P15 permite imponer demandas de un solo lado. La ausencia de dos cores da las de ambos lados. P41–P90 no entran. H97 no reemplaza P10 ni demuestra por sí solo las hipótesis de P40.
* H99 dejó una rama viva con quince marcas. No hay prueba de que reduzca el coste de certificación. No se utilizó.

La dependencia de los cálculos por programa y por registro se especifica en la segunda pasada de AUDIT60.md y en AUDIT61.md dentro del archivo. Los ensayos descartados siguen en la copia íntegra. Para regenerar Proof.md, extraer candidate.zip en una carpeta vacía y copiar assemble.py a una subcarpeta FINAL_PROOF dentro de ella. Ejecutar python3 FINAL_PROOF/assemble.py.
La edición posterior a las auditorías incorpora en P12 una eliminación analítica de órdenes mayores que 105. Se evita maximizar sobre la tabla histórica. Se conserva cross_count.py porque otras cotas siguen usando maxlow. Cross.lean comprueba la implicación numérica. P10 añade una prueba por pesos de la ordenación de filas. Ambos cambios mantienen las mismas interfaces entre secciones.
## Corrección común y alcance formal

Aplicar [la corrección de P11](P11_CORRECTION.md) antes de usar cualquiera de las rutas. Se mantiene la instantánea original para contrastarla. Los teoremas de Lean BL.internal16 y BL.internal106 prueban el enunciado para n = 16 y para n ≥ 106. BL.residual105 reduce cualquier fallo restante a 17–105. Las obligaciones precisas de A61 en Lean figuran en [OBLIGATIONS](../LEAN/OBLIGATIONS.md).
