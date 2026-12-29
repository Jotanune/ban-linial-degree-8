# Argumento de cobertura de pruebas/active.cpp

En el grafo prohibido hipotético se fijan \(q,c,r,H,N,s,L\) como en P3 y P6 de ACTIVE_PROOF.md. Aquí \(r\) es el **mínimo global** de \(|U|\) entre todos los cores óptimos de orden \(c\). No se emplea el desempate fallido de P9. Sólo se generan configuraciones de P6 y sus extensiones posibles, no todos los grafos 8-regulares.

## Parámetros

Para un orden dado son necesarios
\[
 \left\lceil(2n+7)/5\right\rceil\le c\le\lfloor(n+1)/2\rfloor,\quad
 N=c+1,\quad n+1-2c\le s\le\lfloor(N-6)/2\rfloor,\quad q=c+5+s.
\]
El extremo izquierdo para \(c\) viene de P6 y \(r\le5\). El derecho para \(s\) resulta de \(2e(H)=6N-6-2s\ge5N\). Se recorren todos los vectores de grados de \(H\), con \(n_6+2n_7+3n_8=N-6-2s\) y el resto de grado 5. Sea \(M\) la población de grado 5 y \(l=|L|\). Se prueban los tamaños \(3\le l\le\min(14,M)\). Si \(M>l\), cada vértice de grado 5 fuera de \(L\) tiene sus cinco vecinos también fuera de \(L\), lo que exige \(M-l\ge6-(N-M)\). Para el grado en \(L\) de la raíz se prueban todos los valores entre \(\max(2,5-(N-M),2q-3c)\) y \(\min(5,l-1)\). La única poda adicional de parámetros es \(l>6\) y \((l-5)r\ge20\), excluida al final de P6.

## Generación en filas

El vértice 0 es el \(y\) elegido. Tras él se numeran \(L-\{y\}\), los demás vértices de grado 5 y los grados 6, 7 y 8 en grupos separados. Fijada esta clasificación, existe un etiquetado cuya parte superior de la matriz de adyacencia leída por filas es lexicográficamente máxima en su órbita de permutaciones internas a los grupos.

En tal etiquetado, para dos índices del mismo grupo en orden creciente, sus vectores fila omitiendo los dos índices están en orden lexicográfico no creciente, pues de lo contrario la transposición mejora la primera diferencia. Así las columnas con tipo y prefijo anterior iguales llevan primero los unos en la fila que toca decidir. Se prueban todos los números de unos en cada bloque consecutivo igual, respetando grados y la separación de \(L\) del resto de vértices de grado 5. Si un vértice de índice posterior necesita más vecinos que las posiciones disponibles después de la fila en curso, la incidencia en esa fila es forzosa. No se afirma unicidad del representante.

En la recursión se comprueban imposibilidades de grado, la raíz, el mínimo \(r\) de \(L\), los triángulos requeridos y la ausencia de \(K_5\). Al cerrar la fila \(i\), todas las incidencias de \(i\) y de las filas anteriores están decididas. Al finalizar se comprueban conexidad de \(L\) y los borrados que dejan un conjunto 3-degenerado según P6. La rutina kernel elimina iterativamente vértices de grado inferior al umbral, y termina en el mayor subconjunto del mínimo indicado. Cualquier subconjunto válido sobrevive porque su primer vértice borrado habría conservado todos sus vecinos en él.

## Estados y extensiones

* Para cada \(H\) ya reconocido, add_block identifica las componentes de grado 5. Si tienen ciclo, cada uno de sus vértices activa un core \(H-v\) de orden \(c\). Se controla la cota 13 para su unión y la de pérdida máxima al borrar una componente árbol y pelar, según P9.
* Para cada core óptimo conocido de orden \(c\), add_state exige mínimo 4, entre \(r\) y 5 vértices de grado 4, ninguno aislado en esa capa y todos esenciales. Cada exterior conocido tiene a lo sumo cinco vecinos en el core. Si tiene cinco, debe ver toda la capa y produce otro \(H\) por P3. Si tiene cuatro y \(n=2c-1\), cada intercambio con un vértice de grado 4 no adyacente produce un nuevo estado por P7. El nombre interno odd designa esta igualdad exacta. La búsqueda cierra los estados alcanzables y revierte sólo los incorporados en la rama.
* Las comprobaciones en initial_subsets aplican P1 y la cota por degeneración del complemento de cualquier core. Si un conjunto es simultáneamente core y 4-degenerado, su complemento es 3-degenerado y rigen las cotas \(p\ge q\), y orden al menos \(c\) en igualdad. En igualdad de ambos parámetros rige P3.
* El conjunto no añadido induce un grafo 3-degenerado, por ser subconjunto de \(X\). El siguiente vértice es uno de grado mínimo en él. Entre los empatados se elige el de mayor máscara de vecinos anteriores. El control labeled_limit compara cada nuevo vértice con las decisiones anteriores usando sólo los índices disponibles entonces. Los empates exactos permiten ambas elecciones. No es una hipótesis sobre el grafo.
* Si faltan \(b\) vértices y hay \(e\) aristas entre ellos, se conoce \(2e=8b-\sum_{v\text{ colocado}}(8-d(v))\). El próximo vértice conecta con \(k\) anteriores. Se imponen \(k\ge5,\ k\ge9-b,\ k\ge8-\lfloor2e/b\rfloor\) por degeneración, simplicidad y mínimo. Las \(e-8+k\) aristas restantes satisfacen las cotas de simplicidad y de degeneración en \(b-1\) vértices. Todo colocado con déficit \(b\) debe conectarse al vértice actual y los de déficit cero no pueden hacerlo. Se prueban todas las selecciones legales. Al primer paso también se aplica la cobertura de P6.
* La lista de riesgos es una poda opcional. Si \(T\) induce mínimo 3 y el nuevo vértice cubre los vértices de grado 3 de \(T\) y tiene al menos cuatro vecinos en \(T\), entonces \(T\) ampliado es un core. Siempre que al menos tres vértices queden fuera, necesita \(e(T)+k\le5(|T|+1)-n-6\), donde aquí \(k\) cuenta las incidencias hacia \(T\). Se rechaza al alcanzar \(k\ge5|T|-n-e(T)\). Omitir riesgos sólo debilita la poda. Se comprueba también que el nuevo vértice no complete una clique de orden 5.
* En una hoja se comprueban todos los grados y se prueban las particiones binarias no triviales fijando un vértice en el segundo color. Un grafo superviviente sería sólo una candidatura para la certificación independiente solicitada.

## Reproducción

En WSL, con Python 3 y g++ C++20, usar desde la raíz la orden siguiente adaptando los dos extremos al dominio deseado.

~~~sh
python3 pruebas/region.py 16 22 4
~~~

El último número indica procesos locales de cómputo. En las clases \(s=0\) se distribuyen los prefijos a una profundidad fija entre los residuos de un contador común. Cada proceso arranca con los mismos parámetros y recorre los mismos prefijos hasta esa profundidad. Se exige que todos terminen correctamente, con salida de candidatos vacía. Cada registro guarda el número de extensiones aceptadas y probadas por etapa y los totales finales. Una fila individual o una interrupción no certifica el dominio. El script comprueba la huella del fuente compilado en cada ejecución y deja registros por clase en datos/. Las versiones exploratorias anteriores no son requisitos para ejecutar la versión unificada.

**Estado de auditoría.** El registro de órdenes contrastados y la revisión independiente se mantienen en AUDIT.md. No se ha certificado el dominio completo de GOAL.

## Versión 91ef853205

Se conserva en pruebas/active_original.cpp la versión 0e32416290 revisada primero. Para la versión 91ef853205 se añaden dos controles.

* Al terminar las filas de \(L\) se conocen todas las incidencias hacia ella. Por P6, \(H-L\) es 3-degenerado. Si no es vacío tiene un vértice de grado a lo sumo 3. Si \(N-l\ge3\), se tiene \(3N-3-s-5l+e(L)\le3(N-l)-6\), que justifica el test adicional \(e(L)\le2l-3+s\).
* En ciertos prefijos, check_large_prefix repite valid_small en los subconjuntos de tamaño al menos c que contienen el último vértice. No se hace ninguna suposición sobre los subconjuntos no comprobados. Para cada uno de los comprobados, las aristas internas ya se conocen, y todas las implicaciones de P1, P3 y de la masa siguen siendo necesarias al completar el grafo.

La huella del generador es 91ef853205ffad6c03dc7e3c7f16bc2a6558296979fa8fe9eb50877a270fd031. Reproducción en WSL desde la raíz, en una copia de trabajo si se desea preservar los registros anteriores.

~~~sh
python3 pruebas/region.py 16 24 4 > datos/region16_24b.log
python3 pruebas/audit_region.py 16 24 datos/region16_24b.log reg_91ef8532_16_a_24_
~~~

El comprobador revisa el intervalo de clases a partir de las desigualdades, el cierre y los residuos de cada clase, las salidas y los recuentos. Se han completado las 30 clases, 54 trabajos, 3 195 609 marcos, 427 254 524 extensiones iniciales que pasan el control de cubierta y cero candidatos. Los marcos pueden tener representantes repetidos. Las ejecuciones interrumpidas sin COMPLETE no se usan.


## Recorrido por eliminación en pruebas/search02.cpp

El generador para 25 y 26 parte del anterior. Los ejecutables de medición y pruebas/search.cpp y pruebas/search01.cpp son experimentales. El usado en pruebas/fast_region.py es únicamente pruebas/search02.cpp.

* Se conserva el orden de las filas de la capa baja hasta M. Para una componente árbol de esta capa en cualquier marco, P12 da tamaño a lo sumo \(1+s-g\), sin necesitar la mejora de P16. Si \(s=g\), todo vértice no aislado de la capa debe tener al menos r vecinos en ella y cada arista está en triángulo. En la fila M se comprueban estos requisitos para todas las componentes activas. Al quitar una de ellas debe quedar un grafo 3-degenerado. Si no está vacío exige algún vértice alto con grado residual a lo sumo 3, ya que las demás componentes bajas no pierden vecinos. También al ensayar el primer exterior se usa la unión activa completa para la cubierta. P9 justifica esto sin disponer del resto de las filas altas.
* Se fija un triángulo K de la raíz y se usan sus tres filas y todas las bajas, ya completas, para decidir el resto en orden de eliminación de \(H-K\). Este conjunto es 3-degenerado y tiene \(3(N-3)-6-s\) aristas. Al eliminar en cada paso un vértice de grado mínimo, el grado residual se conoce como grado prescrito menos vecinos entre las filas borradas, todas ya completas. No puede ser mayor que tres, y la suma de las diferencias con \(\min(3,|R|-1)\), para R residual, vale s al terminar. No se acepta ningún prefijo con suma mayor. Si se quita un alto se eligen todas sus incidencias restantes, obligando a los que no tengan plazas sobrantes y evitando exceder los grados. Los altos aún sin decidir con vecindad conocida idéntica y mismo grado admiten cualquier permutación. Se toma un segmento inicial en cada grupo y no se impone el orden lexicográfico anterior entre filas altas. Cuando no queden altos se aplican los controles completos de H. El reparto por prefijos se hace a la profundidad \(\min(M-1,N-7)\), independiente del trabajo asignado.
* En vez de todos los subconjuntos, check_cores recorre todos los cores visibles. Para los subconjuntos que violasen \(e(T)\le3t-6\) con \(t\ge5\), eliminar vértices de grado a lo sumo 3 preserva la violación hasta un core (no es posible violar a tamaño cuatro). Los restantes controles de valid_small sólo necesitan cores. Para enumerar, todo subcore propio decide cuál es el primer vértice no obligatorio omitido. Está contenido en el máximo core tras esa omisión y conserva todos los anteriores, que pasan a ser obligatorios en la rama. Se sigue por inducción. El control suplementario ejecutado en ciertos prefijos, que puede omitir conjuntos pequeños, se usa sólo como poda necesaria. Sus omisiones no suponen aceptación de candidatos.
* La revisión de registros se ejecuta con pruebas/audit_fast.py. Si un trabajo se interrumpe o una clase no queda cerrada no cuenta como certificado de la región.

~~~sh
python3 pruebas/fast_region.py 25 26 4 > datos/range25_26.log
python3 pruebas/audit_fast.py 25 26 datos/range25_26.log
~~~


Se agotaron 12 clases y 42 trabajos. El comprobador de registros confirmó 79 958 682 marcos y 702 500 947 extensiones que cumplen la cubierta, con cero supervivientes. Registros datos/range25_26.log y datos/audit_25_26.log, huella de la fuente 1dcd9b941fe7498696681dd11db939e61e2991f13cc98efdb549f3d58bf9cd16, correspondiente a A7.
