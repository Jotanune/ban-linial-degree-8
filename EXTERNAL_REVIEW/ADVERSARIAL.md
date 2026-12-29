# F1 — Prueba adversarial de la reducción a dos raíces

**VALID_WITH_SCOPE** para la cobertura de dominios, los controles de P10 que se precisan abajo y la implicación condicional desde las conclusiones de P40 hasta las dos raíces H97. **CONDITIONAL** para la certificación integral de la ruta acortada. Este informe interno procede de un agente distinto del coordinador y de los autores de las pruebas revisadas. No constituye una revisión externa ni una reproducción de los árboles. No encontré un primer paso falso que refute el enunciado, ni un grafo admisible que lo contradiga.

## Evidencia fijada

Lectura de los pasajes pertinentes de ACTIVE_PROOF, REGION, A60, A61, los dos generadores de P10, sus controles de registros y el motor de H97. SHA-256 de los bytes consultados en la raíz original

| Fichero | SHA-256 |
|---|---|
| ACTIVE_PROOF.md | 5eee9498341060b6685d27092a4598024fd867c1cc253fc245f960f318a0788a |
| AUDIT60.md | 2c22e7d339e73fd21eb161ae22ea3ad14b8b0d60b4db1259cf60ee926b7cecc1 |
| AUDIT61.md | a29db6d7c7f082af8cbcc31cc2c63b7c048b411552f2023206aada34f236aa1c |
| pruebas/active.cpp | 91ef853205ffad6c03dc7e3c7f16bc2a6558296979fa8fe9eb50877a270fd031 |
| pruebas/search02.cpp | 1dcd9b941fe7498696681dd11db939e61e2991f13cc98efdb549f3d58bf9cd16 |
| pruebas/profile97.cpp | 2ef0479a560225c19fc7bf7273ab090e0e1b9cb2a4cee7e3ea06675b45d840fb |
| datos/profile97_0.txt | e4a79b1a3dface064d2053384732746463cbc39376c3ff7b449721cf6a02c233 |
| datos/profile97_1.txt | 61e9a1c29bd0bfbadaa1de6e0af32debbed85cbdee9e27209d4787feb47e4cba |

## Primera pasada — dominios y cambios de cuantificador

El objetivo exige todo grafo simple finito de grado ocho, de orden al menos 16. Dos conjuntos disjuntos no vacíos de grado inducido mínimo cuatro permiten maximizar las aristas internas entre las extensiones que los respetan. Los anclados ya cumplen la condición y el traslado de un no anclado de grado propio d menor que cuatro gana 8−2d aristas. La recíproca toma las dos clases. No se restringen sus tamaños ni la conectividad.

La minimización de P3 es primero por semicorte y luego por tamaño del lado core. La elección adicional del mínimo número r de ajustados sirve para la raíz de P6. Al cambiar de óptimo, el hecho reutilizable es la cota inferior r. No se deduce que todos los óptimos tengan r ajustados. En P10 el bucle recorre \(5c\ge2n+7,\ 2c\le n+1,\ g=n+1-2c\le s\le\lfloor(c-5)/2\rfloor\). Esta última cota viene de \(2e(H)=6(c+1)-6-2s\ge5(c+1)\). El valor de "odd" en los generadores significa \(n=2c-1\). Activar el intercambio de P7 por mera imparidad sería incorrecto.

Los intervalos 16–24 y 25–26 preceden al dominio \(n=2m+\epsilon\ge27\). La reducción superior de P11–P12 antecede a P15–P16. Para contrastar la junta con P40, las filas de A60 antes de P40 son \((\epsilon,k,h)=(1,0,0),(1,0,1),(1,0,2),(0,0,0),(0,0,1),(1,1,0)\). Al suprimir \(4k+2h-2\epsilon=2\) quedan exactamente las tres con \(k=0,\ 0\le h\le\epsilon\). La tabla ya respeta estos dominios en 27–36, sin aplicar a esos órdenes los cálculos que exigen \(n\ge37\). H97 sustituye el tramo posterior a P40. No demuestra por sí mismo la exhaustividad de la tabla ni la eliminación de sus otras tres filas. La alternativa A60 depende además de P42 y de dos cierres distintos. A61 comparte rutinas con esa alternativa, así que los dos dictámenes no son dos implementaciones independientes.

## Segunda pasada — intentos de romper las podas

* P10 cita P12 en REGION al acotar componentes árbol de la capa baja. No hace falta importar restricciones de orden grande. Para una de esas componentes T, P9 da la 3-degeneración de \(X+T\), y cada vértice de T aporta tres incidencias con X. Al restar \(e(X)\) de \(3|X+T|-6\) se obtiene \(e(T)\le s-g\), luego \(|T|\le1+s-g\). Cuando \(s=g\) no hay árbol no trivial. Al completar las filas altas de H menos el triángulo, eliminar un vértice de grado residual d consume \(\min(3,b-1)-d\) de la holgura si quedan b vértices antes del paso. Las filas bajas ya fijan sus incidencias. La elección de orden no altera la necesidad de esta desigualdad.
* El control de P24 sobre subconjuntos de F con arista se obtiene retirando t vértices de grado cinco de H, con pérdida \(5t-e(T)\). Para \(2\le t\le6\), P21 alcanza exactamente el extremo \(m-4\). La eliminación por catálogo de P28 requiere multiplicidad de cubiertas, no basta la lista de ejemplos impresa. El registro datos/audit_links.txt da cuatro estados con una sola cubierta en cada límite \(30-2h\), y cero al aumentar uno. Es una comprobación de coherencia del registro, no una regeneración del catálogo.
* H97. P6 da un triángulo bajo K. Con \(L_0=X,\ L_1=H-K\) los tamaños son \(m-1,m-2+\epsilon\). Se pierden 12 aristas al quitar K. Así los déficits ordinarios son h y \(h+1-\epsilon\). Para \(E(Y)=e(Y)-3|Y|+6+h-\epsilon\) los déficits normalizados son \(\epsilon,1\), también cuando \(\epsilon=1,h=0\). El límite para \(t=|Y|-m\) es \(\max(0,2t-\epsilon)-\epsilon\,\mathbf1_{[-2,2+\epsilon]}(t)\) por simetría y la meseta de P16. Para marcados solos se usa la cota ordinaria más débil con \(m\ge14-\epsilon\). Los restos antes de tantear tienen tamaño al menos cuatro, y tras tantear, al menos tres. El uso de la cota de masa para \(11-\epsilon\) marcados es estricto ya desde 27 y 28.
* Para \(Y=L_z+S,\ r=m-|Y|\), si \(r\ge1-\epsilon,\ E(Y)\ge-\epsilon\), un core en Y forzaría por P15 un semicorte al menos \(|\bar Y|+6+h>|Y|+6+h\). Si \(r\ge-\epsilon,\ E(\bar Y)>-\epsilon\), P15 fuerza un core en el complemento de tamaño al menos m. Si \(E(\bar Y)>0\), basta la cota ordinaria cuando su tamaño es menor. En los tres casos se puede pelar Y. Tras pelar los marcados posibles, si quedan marcados bloqueados, existe un vértice de grado a lo sumo tres en el resto. Si ambos lados se bloquean con marcados, basta exigir la disyunción de esos testigos porque dos lados con mínimo cuatro son imposibles. Exigir un lado predeterminado en el último caso sería excesivo.
* En la transición, si el testigo toca Q entre los marcados, cada subconjunto S queda representado por \(W=S\cap Q\) en las tablas de mínimos sobre superconjuntos y máximos sobre subconjuntos de \(W\cup(C-Q)\). La actualización del déficit al retirar un vértice con d vecinos en su resto es \(f'=f+d-3\). En el cociente por simetría, igualdad de ambos contactos y de las adyacencias fuera del par basta para la transposición del estado reducido. No se presupone un automorfismo del grafo completo. La máscara usa los 15 bits inferiores y el campo superior separa lado y grado. Ninguna regla posterior exige identificar el triángulo original.

## Tercera pasada — ejecución, aritmética y formalización

Ejecuté desde la raíz en WSL los controles de registros conservados

~~~sh
python3 -B pruebas/audit_region.py 16 24 datos/region16_24b.log reg_91ef8532_16_a_24_
python3 -B pruebas/audit_fast.py 25 26 datos/range25_26.log
~~~

Ambos terminaron con éxito. Se verificaron 30 clases en 54 trabajos y 12 clases en 42 trabajos. Los controles confrontan las huellas, la totalidad de residuos, los finales de ejecución y las salidas sin supervivientes. No derivan por sí mismos la corrección del generador.

**Cota independiente para el contador que decide la asignación de trabajos.** Sea \(b_i=\binom{i}{\lfloor i/2\rfloor}\). Una fila con i posiciones futuras tiene peso ya fijado y a lo sumo \(b_i\) opciones. El recorrido de fillrow no repite una máscara en la misma llamada inicial, pues cada bloque fija el número de unos de su prefijo. Para cada clase se reinicia fsteps. En active, \(N\le13\), el reparto ocurre en \(N-5\) y hay a lo sumo 15 poblaciones de grados, 12 valores de l y cuatro de r. Resulta

\[
15\cdot12\cdot4\prod_{i=5}^{12} b_i=4\,782\,044\,455\,372\,800\,000<2^{63}-1.
\]

En search02, \(N\le14\), el reparto ocurre a profundidad positiva a lo sumo \(N-7\). La primera máscara tiene cinco unos y determina r por trianglecheck. Hay a lo sumo diez poblaciones pues \(3n_8+2n_7\le8\). El número de prefijos es a lo sumo

\[
10\cdot12\binom{13}5\prod_{i=7}^{12} b_i=5\,128\,742\,678\,387\,328\,000<2^{63}-1.
\]

Esto excluye el desbordamiento de fsteps para las clases declaradas. No es una cota para todos los contadores de diagnóstico. Las máscaras de vértices requieren a lo sumo 24 y 26 bits respectivamente, dentro de los índices de seen. En record_risks(j) los subconjuntos del prefijo no incluyen j, lo que permite compartir ese cálculo entre hermanos.

Reconté 2 764 530 y 894 521 nodos en los dos registros H97, con cero nodos de tamaño 15 y final "tree exhausted". En exclude, un exceso de tres millones, un déficit de tamaño inadmisible o una rama viva con 15 marcados propagan fallo a la raíz. El punto débil operativo está en main, que usa atoi sin validar los parámetros. Un texto mal formado puede seleccionar la paridad cero. Para reproducir, fijar literalmente las dos llamadas "0 2" y "1 2" y comprobar por separado el éxito y la raíz de cada una. Esto no invalida los dos registros examinados.

## Límites del dictamen

Quedan fuera de esta revisión la reejecución completa de P10, P24–P40 y H97, el control dinámico de comportamiento indefinido y la reconstrucción de cada lema de conteo y de cada programa auxiliar. El tramo P41–P90 se contrastó en su interfaz con A60, sin recertificar sus enumeraciones. No se ha revisado una declaración Lean del resultado principal. Durante este examen LEAN/Check.lean sólo consultaba firmas de Mathlib. Para cerrar la obligación formal se requiere revisar los cuantificadores de la declaración final, sus dependencias y la comprobación por el núcleo. Este informe no modifica el estado canónico de aceptación.
