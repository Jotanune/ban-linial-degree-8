# Ban–Linial en grado 8

**Teorema.** Todo grafo finito, simple, 8-regular y de orden \(n\ge16\) contiene dos conjuntos disjuntos no vacíos que inducen grado mínimo al menos cuatro. En consecuencia admite una partición interna no trivial. No se prescribe el tamaño de las partes.

## Hipótesis de contradicción

Se trabaja por contradicción en un grafo simple finito 8-regular sin partición interna de orden mínimo entre los de orden \(n\ge16\). Los lemas iniciales ni siquiera necesitan la minimalidad de \(n\). No se exige equilibrio.

## Hipótesis y equivalencia

Un core es un conjunto no vacío que induce grado mínimo al menos 4. Dos cores disjuntos se extienden a una partición interna eligiendo, entre las particiones que los mantienen en clases distintas, una que maximiza el número de aristas internas. Un vértice no anclado de grado propio \(i\le3\) ganaría \(8-2i>0\) aristas internas al cambiar de clase. Los anclados ya tienen cuatro vecinos propios. La necesidad es inmediata. En particular \(G\) es conexo y el complemento en vértices de cualquier core es 3-degenerado.

Si \(S\) es cualquier core y \(T=V\setminus S\), se tiene \(e(T)\le3|T|-6\) para \(|T|\ge3\) por eliminación. Luego \(2|T|+12\le e(S,T)\le4|S|\). Si \(|T|<3\) la conclusión de masa también vale directamente. En particular \(3|S|\ge n+6\). Para el caso minimal por inclusión, \(S\) tiene grado mínimo exactamente 4, pues con mínimo 5 se podría borrar cualquier vértice. Borrando uno de grado 4 queda un conjunto 3-degenerado, luego \(e(S)\le 3|S|-5\).


Elegimos como forma común de la prueba el corte de P3. Las etiquetas conservan la numeración de la versión extensa para permitir el cotejo. Los dos usos de P10 son excluir los órdenes de 16 a 26 y garantizar los tamaños mínimos de los restos al final. No se invoca ninguna cota bibliográfica de orden grande.


## P1. Perfil de máximos inducidos

Escribamos \(n=2m+\epsilon\), \(\epsilon\in\{0,1\}\), \(f(t)=\max_{|X|=t}e(X)\), \(a_t=f(t)-f(t-1)\) para \(1\le t\le n\). Por regularidad \(f(n-t)=f(t)+4(n-2t)\), de donde \(a_{n+1-t}=8-a_t\). En todo máximo \(X\) de tamaño \(0<t<n\), quitar o añadir un vértice muestra
\[
 d_X(x)\ge a_t\quad(x\in X),\qquad d_X(y)\le a_{t+1}\quad(y\notin X).
\]
Si \(a_t\ge4\), \(X\) es un core. Su complemento carece de core, así que algún \(y\notin X\) cumple \(d_X(y)\ge5\) y \(a_{t+1}\ge5\). Por iteración y simetría,
\[
 a_t\le3\ (t\le m),\qquad a_{m+1}=4\ \text{si }\epsilon=1,\qquad
 a_t\ge5\ (t>m+\epsilon).
\]
En efecto, un \(t\le m\) con \(a_t\ge4\) forzaría \(a_{n+1-t}\ge5\). Para \(t<m\), todo máximo tiene complemento de grado mínimo al menos 5 y es 3-degenerado. Para \(t=m\) y orden impar el complemento tiene mínimo al menos 4. En orden par ambos lados son máximos y uno carece de core.

## P2. Consecuencias locales para todos los tamaños

Para \(3\le t\le m\) sea \(h(t)=3t-6-f(t)\). Es no negativa y no decreciente por P1. Para \(t=m-\ell\ge3,\ \ell\ge1\), fijemos un máximo \(X\), \(H=V\setminus X\), \(N=|H|\). Entonces
\[
 2e(H)=6N-D,\qquad D=12+2h(t)-4\ell-2\epsilon.
\]
Sea \(P=\{v\in H:d_H(v)=5\}\). Se cumple \(|P|=D+|\{d_H=7\}|+2|\{d_H=8\}|\) contando sólo en \(H\). Además, para **todo** \(S\subseteq H\) con \(|S|\le\ell\),
\[
 e(S)\le\sum_{v\in S}(d_H(v)-5).
\]
En efecto \(e(X\cup S)-e(X)\le3|S|\). Si \(D>0\), se puede añadir un vértice de \(P\) y se obtiene \(a_{t+1}=3\) y otro máximo. Si \(\ell\ge2\), \(P\) es independiente. Si \(\ell\ge3\), cada vértice de grado 6 en \(H\) tiene a lo sumo un vecino en \(P\). No hay conjunto excepcional en esta desigualdad.



## P3. Corte mínimo bajo doble 4-degeneración

Escribimos \(p(X)=4|X|-e(X)\), la mitad del corte. Minimizamos \(p\) entre particiones en dos conjuntos 4-degenerados y llamamos \(q\) al mínimo. El dominio no es vacío. Un core minimal por inclusión es 4-degenerado, pues al quitar un vértice queda un conjunto 3-degenerado. Su complemento es 3-degenerado. Ninguna partición admisible puede tener un lado vacío porque \(G\) no es 4-degenerado.

En un óptimo no pueden ser ambos lados 3-degenerados. Mover un vértice de grado propio a lo sumo 3 reduce \(p\) y añadir un vértice a un conjunto 3-degenerado deja un conjunto 4-degenerado. Por la hipótesis de intersección, un solo lado contiene un core. Este lado entero es un core, por el mismo movimiento. Entre los óptimos escogemos el que minimiza el orden \(c\) del lado que es core, denotado \(C\). Ponemos \(D=V\setminus C\), \(U=\{v\in C:d_C(v)=4\}\) e \(Y=\{z\in D:d_D(z)\le3\}\). Ambos conjuntos son no vacíos por degeneración.

1. Todo \(u\in U\) es esencial, es decir, \(C-u\) es 3-degenerado. En efecto el corte \(C-u,D+u\) sigue siendo admisible con el mismo valor, luego \(C-u\) no puede contener un core por la minimización de \(c\). Por ello \(D+u\) es un core y \(c\le |D|+1\).
2. Se sigue que \(d_D(y)=3\) y \(uy\in E\) para todo \(y\in Y,u\in U\). De aquí \(|U|\le5,\ |Y|\le4\). Todo \(u\in U\) tiene un vecino en \(U\), pues \(C-u\) tiene algún vértice de grado a lo sumo 3. Todo vecino de \(u\) en \(C\) es también esencial, ya que quitarlo hace que \(u\) pase a grado 3.
3. Para \(u\in U,y\in Y\), \(C-u+y\) es otro óptimo de tamaño \(c\) por el lado del core. Los dos lados son 4-degenerados por el punto 1. Se quitan cuatro aristas y se ganan cuatro, y el nuevo lado es un core porque \(y\) ve a todos los vértices de \(U\). En particular los puntos 1–3 se aplican de nuevo.

La cota de masa excluye \(K_5\). Además \(C\ne U\), pues de lo contrario \(|C|\le5\).

## P5. El extremo opuesto y los empates

En esta sección \(A,B\) es un corte de valor \(q\) con lados 4-degenerados y \(A\) es su lado core. No se exige que \(A\) tenga orden \(c\). Sean \(P=A_4\), \(Y=B_{\le3}\), donde el subíndice indica el grado en el propio lado. Para cada \(u\in P\), \(A-u,B+u\) sigue siendo admisible con valor \(q\). Si \(u\) tiene un vecino en \(P\), el lado \(A-u\) no es un core, de modo que \(B+u\) es un core y \(A-u\) es 3-degenerado. Por ello todos los vértices no aislados de \(G[P]\) ven a todo \(Y\), y los vértices de \(Y\) tienen grado propio 3 si hay una arista en \(P\). Cuando \(A\) tiene orden \(n+1-c\), todo \(z\in B\) de grado propio 4 debe tocar cada arista de \(P\). En efecto, \(A+z\) es un core óptimo más grande, y una arista de grado 4 en él daría por el razonamiento anterior un core óptimo de orden \(c-1\). El orden \(n+1-c\) con una arista en \(P\) se alcanza tomando \(A=D+u\) en P3.

**Si \(A\) tiene el mayor orden entre todos los cores de cortes óptimos, \(P\) es independiente.** En primer lugar \(B\) no tiene vértices de grado propio 4, pues añadir uno de ellos a \(A\) da un core mayor con el mismo valor y mantiene la 4-degeneración. Supongamos que \(P\) contiene una arista. Para cada extremo \(u\) de una de estas aristas y cada \(y\in Y\), el intercambio entre \(u\) e \(y\) produce otro core óptimo del mismo orden por el argumento de P3. Ningún \(y'\in Y-y\) puede ser no vecino de \(y\), pues su grado en \(B-y+u\) sería 4. Así \(Y\) es una clique. Con una arista de \(P\) formaría una clique de orden \(|Y|+2\), de donde \(|Y|\le2\). Como \(\delta(B)=3\), \(B\setminus Y\) es no vacío y tiene un vértice \(z\) de grado a lo sumo 3 en ese conjunto por degeneración. Tiene al menos 5 vecinos en \(B\), por lo que \(|Y|=2\), \(d_B(z)=5\) y ve a ambos. Intercambiando \(u,y\), \(z\) tiene que ver a \(u\) para no caer a grado 4. Esto vale para ambos extremos de una arista de \(P\). Junto con \(Y\) y \(z\) forman un \(K_5\), contradicción.

Por tanto el máximo orden de un lado core óptimo es al menos \(n+2-c\). En particular, el mínimo \(c\) y el máximo no corresponden a un único cambio de lado.

**Eliminaciones simultáneas.** En cualquier óptimo, si \(I\subseteq P\) es independiente, para todo \(J\subseteq I\) ambos lados \(A-J,B+J\) siguen siendo 4-degenerados con valor \(q\). En \(B+J\) se pueden quitar primero los nuevos vértices, de grado 4. Luego exactamente una de las dos condiciones se cumple
\[
 \forall v\in A\setminus I,\quad d_J(v)\le d_A(v)-4,
 \qquad
 \forall w\in Y,\quad d_J(w)\ge4-d_B(w).
\]
Esto se debe a que cada condición significa que uno de los lados es un core entero y los vértices en \(I\) conservan grado propio 4. El problema pendiente es excluir la coexistencia de estas restricciones en toda la familia de óptimos.

## P6. Componente de grado cinco

Fijemos un óptimo de P3 de orden \(c\), eligiendo \(|U|=r\) lo menor posible. Para \(y\in Y\) formemos \(H=C+y,\ X=V\setminus H,\ N=c+1\). Sea \(L\) la componente de \(y\) en el subgrafo inducido por los vértices de grado 5 de \(H\). El mínimo en \(H\) es 5 por P3. Escribamos \(s=q-c-5\). Entonces
\[
 s\ge n+1-2c\ge0,\quad p(H)=q-1,\qquad 2e(H)=6N-6-2s.
\]
En efecto, \(q\ge |D|+6\) por 3-degeneración de \(D\). Es aplicable la cota pues \(\delta(D)=3\). En particular \(r\ge 2q-3c\) por suma de grados en \(C\) y \(5c\ge2n+12-r\).

Para cada \(v\in L\), \(H-v\) es un core óptimo de orden \(c\) y sus vértices de grado 4 son exactamente \(N_L(v)\). Se prueba siguiendo un camino desde \(y\) mediante el intercambio de P3. Por tanto \(\delta(L)=r\ge2\) y cada arista de \(L\) está en un triángulo de \(L\). Borrar dos vértices adyacentes de \(L\), o un \(v\in L\) y cualquier vecino distinto de \(v\) de algún \(t\in N_L(v)\), deja un conjunto 3-degenerado por esencialidad en P3.

Sea \(x\in X\) con \(d_X(x)\le3\), que existe por degeneración. Para todo \(v\in L\), \(X+v\) tiene grado mínimo 3. Así \(d_H(x)\in\{5,6\}\). Si vale 6, \(x\) ve todo \(L\). Si vale 5 y \(xv\) no es arista, \(x\) ve todo \(N_L(v)\) por P3 en \(H-v\). En particular \(S=N_H(x)\cap L\) cubre todas las aristas de \(L\), y \(R=L\setminus S\) es independiente. Cada vértice de \(S\) que ve a \(R\) tiene también un vecino en \(S\), por el triángulo. Por conteo \(r|R|\le4|S|\). Si \(|S|=5\), no puede darse igualdad en la última cota pues daría grado 1 en \(S\) a sus cinco vértices. Luego \(|L|\le14\) en cualquier orden.

## P7. Regla adicional cuando \(n=2c-1\)

Sea \(C\) cualquier core óptimo de tamaño \(c\), \(u\in U=C_4\), \(z\notin C\). Si \(d_C(z)=4\) y \(zu\) no es arista, entonces \(C-u+z\) es otro core óptimo de tamaño \(c\). En efecto \(D+u\) también tiene tamaño \(c\) y es un core óptimo por P3. Su vértice \(z\) tiene grado interno 4, por lo que también es esencial. Aplicar P3 al otro lado demuestra la regla. En particular \(N(z)\) cubre todas las aristas de \(G[U]\).

Sea ahora \(K\) cualquier triángulo de la componente \(L\) de P6. Para cada par \(u,v\) de sus vértices, \(X+u+v\) es un core óptimo de tamaño \(c\), pues \(v\) es de grado 4 en \(H-u\). El tercer vértice \(w\) tiene grado 3 en \(H-u-v\), de manera que por P3 \(X+K\) tiene mínimo 5. Se obtienen dos subgrafos de grado mínimo 5 cuya intersección es un triángulo y cuya unión es todo \(G\). Cada vértice del triángulo tiene exactamente tres vecinos en cada uno de los dos exteriores. Esta deducción requiere \(n=2c-1\), no sólo la paridad impar.

## P8. Recuento de recorridos utilizado en P21

Si un grafo de orden M tiene grado medio al menos \(d>2\), eliminar vértices de grado a lo sumo uno deja un grafo no vacío de orden \(M'\) y media \(D'\ge d\). Cada eliminación mantiene o aumenta la media. Para \(j\ge1\) hay en el grafo residual al menos \(M'D'(D'-1)^{j-1}\) recorridos orientados de longitud j sin retroceso inmediato.

Para contar por abajo, partimos de una arista orientada uniforme y en cada paso elegimos uniformemente un vecino distinto del anterior. La arista orientada de cada paso sigue siendo uniforme por suma sobre sus posibles predecesoras. Denotemos por \(\pi(W)\) la probabilidad del recorrido \(W\). Por concavidad del logaritmo el logaritmo del número de recorridos es al menos
\[
 \mathbb E\log(1/\pi(W))=\log(M'D')+
 (j-1)\frac{\sum_v d_v\log(d_v-1)}{M'D'}
 \ \ge\ \log(M'D')+(j-1)\log(D'-1),
\]
donde \(d_v\) son los grados residuales y \(x\log(x-1)\) es convexa para \(x\ge2\) pues su segunda derivada es \((x-2)/(x-1)^2\). 

## P9. Reducción de la capa de grado 5

Usamos primero cualquier \(H=C+y\) de P6, sin minimizar \(r\). Escribimos \(P=H_5\) y llamamos activo a \(v\in P\) si \(H-v\) es 4-degenerado. Por P3, la condición equivale a que \(H-v\) sea un core óptimo de tamaño \(c\), ya que \(X+v\) es 3-degenerado y \(p(H-v)=q\). La componente de \(y\) es activa y lo mismo vale para la componente entera de cada activo.

**Activación de ciclos**. Sea \(L\) una componente activa y \(S\ne\varnothing\) disjunto de \(L\) sin aristas hacia \(L\), en \(H\). Si \(X\cup S\) es 4-degenerado, entonces
\[
 e(S)<\sum_{v\in S}(d_H(v)-4).
\]
En efecto, para \(v\in L\) el lado \(X\cup S\cup\{v\}\) es 4-degenerado y \(v\) tiene grado propio 3. El otro es subconjunto de \(H-v\), 4-degenerado. El semitamaño del corte es \(q+\sum_S(d_H-4)-e(S)\). Si fuese a lo sumo \(q\), tendría que ser óptimo y el segundo lado sería un core de tamaño \(c-|S|<c\), imposible.

En particular, cualquier otra componente de \(P\) con ciclo, tomada como \(S\), da un 5-core en \(X\cup S\). Todo 5-core de \(H\) debe entonces tocar \(S\) y contenerlo entero, porque cada vértice de \(S\) sólo tiene cinco vecinos en \(H\). De ahí la activación de toda la componente. Recíprocamente, cada componente activa tiene mínimo 2 y contiene un ciclo. Si \(W\) es un 5-core propio de \(H\), contiene \(L\) y sus vecinos. Aplicando la desigualdad a \(H\setminus W\) queda \(p(W)\ge q\), luego \(3|W|\ge2q\). Eliminar cualquier componente árbol de \(P\) deja algún 5-core (pues si todos la tocasen, sería activa). Aun tras pelar hasta mínimo 5 se pierden por ello a lo sumo \(\lfloor(N-8-2s)/3\rfloor\) vértices.

**Tamaño de la unión activa**. Sea \(L_*\) la unión de las componentes activas. La unión \(L_*\) completa tiene a lo sumo 13 vértices. En efecto un exterior \(x\) con \(d_X=2\) los ve todos, y uno con \(d_X=3\) toca cada arista. En el segundo caso \(S=N(x)\cap L_*\) tiene a lo sumo cinco vértices y \(R=L_*\setminus S\) es independiente. Cada vértice de \(S\) tiene un vecino en \(S\) porque toda arista está en un triángulo. Si \(|S|\le4\), \(2|R|\le4|S|\) basta. Si \(|S|=5\) y \(|R|\ge9\), las al menos 18 aristas hacia \(R\) dejan a lo sumo siete incidencias internas en \(S\). Por falta de aislados, \(S\) induce un camino de tres vértices más una arista disjunta. Toda vecindad de \(R\) en \(S\) contiene una arista interna. Por ello el centro del camino y un extremo de la arista disjunta cubren con sus vecindades a \(R\). Sólo disponen de \(3+4\) vecinos fuera de \(S\), contradicción.

## P10. Órdenes de 16 a 26

En este paso usamos también el siguiente argumento local de P12. Si T es un árbol de la capa de grado cinco del marco mínimo, \(X+T\) es 3-degenerado por P9. Contando aristas en él se obtiene \(e(T)\le s-g\). Esta deducción no requiere ninguna exclusión previa de órdenes pequeños.

### Argumento de cobertura de pruebas/active.cpp

En el grafo prohibido hipotético se fijan \(q,c,r,H,N,s,L\) como en P3 y P6 de esta demostración. Aquí \(r\) es el **mínimo global** de \(|U|\) entre todos los cores óptimos de orden \(c\). No se emplea el desempate fallido de P9. Sólo se generan configuraciones de P6 y sus extensiones posibles, no todos los grafos 8-regulares.

### Parámetros

Para un orden dado son necesarios
\[
 \left\lceil(2n+7)/5\right\rceil\le c\le\lfloor(n+1)/2\rfloor,\quad
 N=c+1,\quad n+1-2c\le s\le\lfloor(N-6)/2\rfloor,\quad q=c+5+s.
\]
El extremo izquierdo para \(c\) viene de P6 y \(r\le5\). El derecho para \(s\) resulta de \(2e(H)=6N-6-2s\ge5N\). Se recorren todos los vectores de grados de \(H\), con \(n_6+2n_7+3n_8=N-6-2s\) y el resto de grado 5. Sea \(M\) la población de grado 5 y \(l=|L|\). Se prueban los tamaños \(3\le l\le\min(14,M)\). Si \(M>l\), cada vértice de grado 5 fuera de \(L\) tiene sus cinco vecinos también fuera de \(L\), lo que exige \(M-l\ge6-(N-M)\). Para el grado en \(L\) de la raíz se prueban todos los valores entre \(\max(2,5-(N-M),2q-3c)\) y \(\min(5,l-1)\). La única poda adicional de parámetros es \(l>6\) y \((l-5)r\ge20\), excluida al final de P6.

### Generación en filas

El vértice 0 es el \(y\) elegido. Tras él se numeran \(L-\{y\}\), los demás vértices de grado 5 y los grados 6, 7 y 8 en grupos separados. Fijada esta clasificación, existe un etiquetado cuya parte superior de la matriz de adyacencia leída por filas es lexicográficamente máxima en su órbita de permutaciones internas a los grupos.

En tal etiquetado, para dos índices del mismo grupo en orden creciente, sus vectores fila omitiendo los dos índices están en orden lexicográfico no creciente, pues de lo contrario la transposición mejora la primera diferencia. Así las columnas con tipo y prefijo anterior iguales llevan primero los unos en la fila que toca decidir. Se prueban todos los números de unos en cada bloque consecutivo igual, respetando grados y la separación de \(L\) del resto de vértices de grado 5. Si un vértice de índice posterior necesita más vecinos que las posiciones disponibles después de la fila en curso, la incidencia en esa fila es forzosa. No se afirma unicidad del representante.

En la recursión se comprueban imposibilidades de grado, la raíz, el mínimo \(r\) de \(L\), los triángulos requeridos y la ausencia de \(K_5\). Al cerrar la fila \(i\), todas las incidencias de \(i\) y de las filas anteriores están decididas. Al finalizar se comprueban conexidad de \(L\) y los borrados que dejan un conjunto 3-degenerado según P6. La rutina kernel elimina iterativamente vértices de grado inferior al umbral, y termina en el mayor subconjunto del mínimo indicado. Cualquier subconjunto válido sobrevive porque su primer vértice borrado habría conservado todos sus vecinos en él.

### Justificación alternativa de la ordenación

La prueba formal en OrderRows.lean usa pesos \(w_i=(N+1)^{N-i}\), con \(0\le i<N\). Maximizamos \(\sum_{i,j}w_i w_j A_{ij}\) sobre las numeraciones que respetan los grupos de tipos, donde A es la matriz de adyacencia del marco. Permutar dos posiciones \(i<j\) de un mismo grupo cambia el valor en
\[
  2(w_i-w_j)\sum_{a\notin\{i,j\}}w_a(A_{ja}-A_{ia}).
\]
Los bucles no aportan nada y el sumando de la arista ij se cancela. Cada peso supera la suma de todos los posteriores, pues cada uno de ellos vale a lo sumo la fracción \(1/(N+1)\) del actual. En la primera diferencia de las filas fuera de i,j el uno ha de estar en la fila i. Por simetría, en una fila anterior a i las columnas con tipo y prefijo iguales llevan los unos primero. El comprobador de referencia de Lean puede usar esta ordenación en todos los grados del marco sin imponer el pelado especial del segundo generador.

### Estados y extensiones

* Para cada \(H\) ya reconocido, add_block identifica las componentes de grado 5. Si tienen ciclo, cada uno de sus vértices activa un core \(H-v\) de orden \(c\). Se controla la cota 13 para su unión y la de pérdida máxima al borrar una componente árbol y pelar, según P9.
* Para cada core óptimo conocido de orden \(c\), add_state exige mínimo 4, entre \(r\) y 5 vértices de grado 4, ninguno aislado en esa capa y todos esenciales. Cada exterior conocido tiene a lo sumo cinco vecinos en el core. Si tiene cinco, debe ver toda la capa y produce otro \(H\) por P3. Si tiene cuatro y \(n=2c-1\), cada intercambio con un vértice de grado 4 no adyacente produce un nuevo estado por P7. El nombre interno odd designa esta igualdad exacta. La búsqueda cierra los estados alcanzables y revierte sólo los incorporados en la rama.
* Las comprobaciones en initial_subsets aplican P1 y la cota por degeneración del complemento de cualquier core. Si un conjunto es simultáneamente core y 4-degenerado, su complemento es 3-degenerado y rigen las cotas \(p\ge q\), y orden al menos \(c\) en igualdad. En igualdad de ambos parámetros rige P3.
* El conjunto no añadido induce un grafo 3-degenerado, por ser subconjunto de \(X\). El siguiente vértice es uno de grado mínimo en él. Entre los empatados se elige el de mayor máscara de vecinos anteriores. El control labeled_limit compara cada nuevo vértice con las decisiones anteriores usando sólo los índices disponibles entonces. Los empates exactos permiten ambas elecciones. No es una hipótesis sobre el grafo.
* Si faltan \(b\) vértices y hay \(e\) aristas entre ellos, se conoce \(2e=8b-\sum_{v\text{ colocado}}(8-d(v))\). El próximo vértice conecta con \(k\) anteriores. Se imponen \(k\ge5,\ k\ge9-b,\ k\ge8-\lfloor2e/b\rfloor\) por degeneración, simplicidad y mínimo. Las \(e-8+k\) aristas restantes satisfacen las cotas de simplicidad y de degeneración en \(b-1\) vértices. Todo colocado con déficit \(b\) debe conectarse al vértice actual y los de déficit cero no pueden hacerlo. Se prueban todas las selecciones legales. Al primer paso también se aplica la cobertura de P6.
* La lista de riesgos es una poda opcional. Si \(T\) induce mínimo 3 y el nuevo vértice cubre los vértices de grado 3 de \(T\) y tiene al menos cuatro vecinos en \(T\), entonces \(T\) ampliado es un core. Siempre que al menos tres vértices queden fuera, necesita \(e(T)+k\le5(|T|+1)-n-6\), donde aquí \(k\) cuenta las incidencias hacia \(T\). Se rechaza al alcanzar \(k\ge5|T|-n-e(T)\). Omitir riesgos sólo debilita la poda. Se comprueba también que el nuevo vértice no complete una clique de orden 5.
* En una hoja se comprueban todos los grados y se prueban las particiones binarias no triviales fijando un vértice en el segundo color. Un grafo superviviente sería sólo una candidatura para la certificación independiente solicitada.

### Versión 91ef853205

Se conserva en pruebas/active_original.cpp la versión 0e32416290 revisada primero. Para la versión 91ef853205 se añaden dos controles.

* Al terminar las filas de \(L\) se conocen todas las incidencias hacia ella. Por P6, \(H-L\) es 3-degenerado. Si no es vacío tiene un vértice de grado a lo sumo 3. Si \(N-l\ge3\), se tiene \(3N-3-s-5l+e(L)\le3(N-l)-6\), que justifica el test adicional \(e(L)\le2l-3+s\).
* En ciertos prefijos, check_large_prefix repite valid_small en los subconjuntos de tamaño al menos c que contienen el último vértice. No se hace ninguna suposición sobre los subconjuntos no comprobados. Para cada uno de los comprobados, las aristas internas ya se conocen, y todas las implicaciones de P1, P3 y de la masa siguen siendo necesarias al completar el grafo.

La huella del generador es 91ef853205ffad6c03dc7e3c7f16bc2a6558296979fa8fe9eb50877a270fd031. Reproducción en WSL desde la raíz, en una copia de trabajo si se desea preservar los registros anteriores.

~~~sh
python3 pruebas/region.py 16 24 4 > datos/region16_24b.log
python3 pruebas/audit_region.py 16 24 datos/region16_24b.log reg_91ef8532_16_a_24_
~~~

El comprobador revisa el intervalo de clases a partir de las desigualdades, el cierre y los residuos de cada clase, las salidas y los recuentos. Se han completado las 30 clases, 54 trabajos, 3 195 609 marcos, 427 254 524 extensiones iniciales que pasan el control de cubierta y cero candidatos. Los marcos pueden tener representantes repetidos. Las ejecuciones interrumpidas sin COMPLETE no se usan.


### Recorrido por eliminación en pruebas/search02.cpp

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


El primer recorrido cubre de 16 a 24, con 30 clases y 54 trabajos. El segundo cubre 25 y 26, con 12 clases y 42 trabajos. Los dos registros íntegros están en datos/region16_24b.log y datos/range25_26.log. Se verifican con sus registros por trabajo y los archivos de salida. Todos se incluyen en el archivo congelado. En cada clase la suma de supervivientes es cero.


## P11. Dos órdenes de eliminación y una cota por el cruce de dos cortes

La prueba de esta sección depende de P3, P6 y P9. Es independiente del conteo de recorridos de P8. Usamos el triángulo \(K\) de P6. Escribamos
\[
 A=H\setminus K,\quad B=X,\quad |A|=a=c-2,\quad |B|=b=a+g,\quad
 g=n+1-2c,\qquad q=a+7+s,\quad s\ge g.
\]
Los tres vértices de \(K\) tienen tres vecinos en cada ala. Para cada \(z\in K\), con \(\{u,v\}=K-z\), los cortes
\[
 (A+u+v,B+z),\qquad (A+z,B+u+v)
\]
son óptimos con lado core el primero y el segundo, respectivamente, por P3. En particular \(A,B\) son 3-degenerados y \(p(B)=q-1\).

### Ajuste del ala B

Como en V2 de VARIACIONAL.md, hay \(S\subseteq B,\ R=B\setminus S\) con \(H'=K+R\) de mínimo 5. Se obtiene moviendo de B hacia A sucesivamente cualquier vértice de grado a lo sumo 4 en K unido al resto actual de B. El vértice tiene exactamente cuatro vecinos allí, todos fuera de K, porque cada par de K con el resto de B es un core. Los dos tipos de corte anteriores conservan el valor y la 4-degeneración. En el segundo, el lado que recibe el vértice sigue teniendo a \(z\) de grado 3. En el primero, el lado que lo recibe sigue siendo un core. Esto prueba la inducción. Cada vértice movido tiene cuatro vecinos en A y los anteriores juntos y cuatro en R y los posteriores juntos. Al final \(|S|\le g\) por el mínimo c, y \(p(H')=q-1\). Escribimos \(X'=A+S\).

### Exceso de la capa baja del ala ajustada

En \(H'\) llamemos activo a un vértice de grado 5 cuya eliminación deja un conjunto 4-degenerado. Los tres de K son activos por los cortes ya descritos. La actividad es constante por componente de \(H'_5\), porque cualquier 5-core que toque una componente debe incluirla entera. Toda componente inactiva \(F\) satisface \(e(F)\le |F|\). De lo contrario \(X'+F\) sería 4-degenerado al ser disjunto de un 5-core de \(H'-F\). Tomando \(v\in K\), \(X'+F+v\) también lo sería, pues v tiene grado 3 allí. Su complemento está en \(H'-v\) y su valor es \(q+|F|-e(F)<q\), absurdo.

Fijemos \(x\in X'\) de grado propio \(d\le3\), que existe porque \(X'\) es 3-degenerado. Todo ciclo inducido de la parte activa contiene al menos \(5-d\) vecinos de x. En efecto, omitiendo un vértice w cualquiera del ciclo se obtiene un camino J. El lado \(X'+J\) es 4-degenerado quitando primero los extremos del camino. Su valor es \(q-1+|J|-e(J)=q\). El complemento está en \(H'-v\) para \(v\in J\), es 4-degenerado y tiene a w de grado 3. Luego \(X'+J\) es un core. Esto obliga a x a tener al menos \(4-d\) vecinos incluso tras omitir cualquiera de los vértices. Como K es un ciclo, \(d=2\) o \(3\).

Hay a lo sumo \(8-d\) vecinos de x en la parte activa. Podemos borrar hasta cuatro de ellos, dejando a lo sumo \(4-d\) y eligiendo que entre los borrados estén dos de K. Lo que queda de la parte activa es un bosque. Por tanto cualquier subconjunto de \(H'_5\) tiene exceso de aristas sobre vértices a lo sumo 14. Para verlo, en la parte activa completa hemos quitado \(k\le4\) vértices y a lo sumo \(5k-1\) aristas. Si queda un vértice, el exceso es a lo sumo \(4k-2\). Si no queda ninguno, basta simplicidad. El mismo límite vale en subconjuntos, ya que cada componente activa con ciclo alcanza su exceso máximo tomando toda ella (reincorporar vértices conectados no lo disminuye), y los árboles y componentes inactivas tienen exceso no positivo. En H el límite es 13 por P9 y V6. En efecto, si un x ve toda la parte activa, tiene a lo sumo seis vértices. En otro caso una cubierta de cinco o menos vértices sin aislados da a lo sumo 22 aristas, y el grado máximo 5 concluye separando los órdenes hasta 9 y desde 10.


### Ancho de los prefijos

Fijemos órdenes de eliminación de A y B con a lo sumo tres vecinos posteriores. En cualquier prefijo P de longitud i en A ponemos
\[
 D_P=\sum_{v\in P}(3-d_{\rm posterior}(v)),\qquad \lambda_P=\sum_{v\in P}(6-d_{K+A}(v)).
\]
Análogamente para un prefijo Q de longitud j en B, con \(K+B\), y para el orden inducido en R, con \(K+R\). Las aristas de K hacia un ala no se cuentan al definir vecinos posteriores. Valen las identidades
\[
 e(K+P)=3+3i-\lambda_P+D_P,\qquad
 e(K+P,A-P)=9+\lambda_P-2D_P.
\]
En la primera contamos los vecinos anteriores o en K, y en la segunda restamos dos veces las aristas internas de la suma de grados en \(K+A\). Análogamente en B.

Si entre los i vértices hay l de grado 5 en H, estos requieren en total \(2l+D_{P,5}\) incidencias hacia los anteriores o K. Las que vienen de K u otros de grado 5 son a lo sumo \(l+13\), por el exceso de la capa baja aplicada a K y esos l vértices, restando el triángulo. Las que vienen de los otros \(i-l\) anteriores son a lo sumo \(3(i-l)-(D_P-D_{P,5})\). Dado que \(\lambda_P\le l\), se tiene
\[
 4\lambda_P\le3i+13-D_P.
\]
Para un prefijo en R se obtiene lo mismo con constante 14.

Para transferir la cota a B escribamos \(Q_0=Q\cap R,\ Q_1=Q\cap S,\ d=|Q_1|\). Se tiene
\[
 D_{Q_0}^{R}\ge D_Q+d,\qquad e(K+Q)\ge e(K+Q_0)+d.
\]
En efecto, al sumar los grados en B de los vértices de \(Q_1\) obtenemos al menos \(4d+e(Q_1)\) por el orden de traslado de S. Sus vecinos posteriores en el orden de B suman \(3d-D_{Q,1}\), donde el último término es el déficit aportado por \(Q_1\). Descontando las \(e(Q_1)\) aristas internas quedan al menos \(d+D_{Q,1}\) aristas desde vértices anteriores de \(Q_0\) a \(Q_1\). Producen el incremento de déficit en R y también la segunda desigualdad. Aplicando las fórmulas de aristas internas a Q y a \(Q_0\) se obtiene
\[
 \lambda_Q \le 2d+\lambda^{R}_{Q_0}+D_Q-D^{R}_{Q_0}
 \le \frac{3j+14-D_Q}{4}.
\]
En particular, escribiendo \(t=i+j\),
\[
 e(K+P,A-P)+e(Q,B-Q)
 =9+e(K,Q)+\lambda_P+\lambda_Q-2D_P-2D_Q
 \le 18+(3t+27)/4. \tag{5}
\]

### Cruce discreto

Hay prefijos P y Q tales que
\[
 Z=K+P+Q\ \text{es 3-degenerado},\quad
 W=K+P+(B-Q)\ \text{y su complemento son 4-degenerados}.
\]
Además el complemento de Z es 4-degenerado. Para probarlo, para cada j sea \(u(j)\) el menor i para el que Z contiene un core y \(v(j)\) su análogo para W. Existen porque H es un core. La primera función es no creciente y la segunda no decreciente. Tenemos \(u(0)>v(0)=0\), \(v(b)>u(b)=0\), ya que \(K+B\) contiene un core.

Si \(u(j)=v(j)\), el valor común es positivo. Con i nulo los dos cores necesitarían al menos dos vértices de K cada uno, porque un vértice de K tiene sólo tres vecinos en B y B es 3-degenerado. Un vértice común de K necesitaría al menos dos vecinos en cada uno de \(Q,B-Q\), imposible. Tomamos entonces i una unidad por debajo del valor común. Z y W son 3-degenerados y sus complementos se hacen 3-degenerados al quitar el próximo vértice de A. Aquí y en lo que sigue basta observar que añadir un vértice arbitrario a un grafo 3-degenerado lo hace a lo sumo 4-degenerado.

Si no hay igualdad, elijamos j con \(u(j)>v(j)\), \(u(j+1)<v(j+1)\). Usamos
\[
 i=\min\{u(j),v(j+1)\}-1.
\]
Ambos términos del mínimo son positivos. Z es 3-degenerado y W queda 3-degenerado al quitar el próximo vértice de B. Si \(u(j)\le v(j+1)\), al añadir a Z el próximo vértice de A surge un core. En caso contrario \(u(j+1)\le i\) y basta añadir el próximo vértice de B. El complemento de Z queda por tanto 3-degenerado al retirar el vértice añadido.

Si \(i\ge v(j)\), W contiene un core y su complemento es 3-degenerado. Si \(i<v(j)\), de \(v(j)<u(j)\) y \(v(j)\le v(j+1)\) se deduce \(i+1=v(j)\). Entonces W es 3-degenerado y al añadir el próximo vértice de A surge un core. En todos los casos los dos cortes son admisibles. No hace falta un mismo vértice que cambie ambas condiciones.

### Consecuencia numérica

En el cruce,
\[
 p(Z)\ge\max(q,9+t),\qquad p(W)\ge q.
\]
Por otra parte, sumando los dos semicortes arista a arista,
\[
 p(Z)+p(W)=p(B)+e(K+P,A-P)+e(Q,B-Q).
\]
Cada arista entre B y H se corta exactamente una vez, y las aristas internas de cada ala que cruzan su prefijo se cortan dos veces. Por (5) y \(p(B)=q-1\),
\[
 \max(q,9+t)+1\le 18+(3t+27)/4 .
\]
De aquí \(t\le59\) y \(q\le68\). Como \(q=a+7+s,\ s\ge g\), obtenemos \(a+s\le61\) y
\[
 \boxed{n=2a+3+g\le125-g-2(s-g)\le125}.
\]
Esta deducción, auditada en AUDIT.md, no emplea hipótesis de equilibrio de la partición buscada.

## P12. Cuánto pueden aportar los árboles

Este refinamiento de P11 da una cota para órdenes grandes. En P10, para 25 y 26, se usa únicamente la cota para un árbol T del marco mínimo, \(e(T)\le s-g\). Vale en todo orden porque \(X+T\) es 3-degenerado por P9 y \(e(X)+3|T|+e(T)\le3|X+T|-6\). Para el cómputo de cotas que sigue supongamos \(n>93\). Cualquier conjunto de hasta 14 vértices es 3-degenerado por la cota de masa.

### Aristas de la capa baja

En un marco mínimo como H, la unión F de las componentes activas tiene a lo sumo 21 aristas y exceso a lo sumo 10. Si un exterior x de grado propio a lo sumo 3 ve todo F, basta el límite de seis vértices. En otro caso, sea \(S_0=N(x)\cap F\), cubierta de tamaño \(k\le5\) sin aislados, y sea \(z=|F|\). Tenemos
\[
 e(F)\le 5k-e(S_0),\qquad 2e(F)\le5z,\qquad
 e(F)\le3z-3-k
\]
por grados y por 3-degeneración de \(F+x\). Si \(k\le4\), \(e(F)\le18\), que basta separando \(z\le7\) y \(z\ge8\). Para \(k=5\), si \(e(S_0)=3\), el camino de orden tres de la cubierta tiene dos hojas cuyos vecinos exteriores son vecinos también del centro, por los triángulos. El centro sólo tiene tres plazas, y se pierden al menos dos incidencias del límite \(5k-e(S_0)\). Si \(e(S_0)\ge4\), el límite es 21.

Con \(k=5\), la cota de exceso 10 queda demostrada para \(z\le9\) y \(z\ge11\). En \(z=10\) sólo hay que excluir \(e(F)=21\). Ello requiere cuatro aristas en la cubierta, con sus cinco vértices saturados a grado 5. No puede tener hojas adyacentes a un vértice de grado al menos dos en la cubierta por el argumento del centro. Por tanto consta de un triángulo y una arista disjunta. Los extremos de la arista comparten sus cuatro vecinos exteriores. Cada vértice del triángulo tiene tres vecinos exteriores. De los cinco exteriores a la cubierta en F, al menos tres tocan el triángulo y cada uno que lo toca tiene al menos dos vecinos en él. Entre los cuatro que ven la arista, al menos dos ven también el triángulo. Estos últimos, tomados todos junto con \(S_0\) y x, dan un core. En efecto cada vértice del triángulo conserva al menos dos de sus tres vecinos exteriores al descartar al único posible que no ve la arista. Contradicción. En cualquier subconjunto de F sigue valiendo la cota de exceso, porque las componentes enteras son conexas y con ciclo.

En un marco mínimo, toda componente árbol T de la capa baja satisface \(e(T)\le\rho\), donde \(\rho=3|X|-6-e(X)\) es el déficit del exterior. Por P9, \(X+T\) es 3-degenerado. Cada vértice de T aporta tres vecinos hacia X y esto da la desigualdad. En particular \(T\) tiene tamaño a lo sumo \(\rho+1\).

En el marco ajustado \(H'=K+R\) de P11 escribamos \(u=|S|,\ r'=g-u\). Su exterior \(X'\) tiene déficit \(\rho'=s-u\) pues \(p(X')=q-1\). Una componente inactiva T cumple igualmente \(e(T)\le\rho'\) al ser \(X'+T\) disjunto de un 5-core. Puede ser unicíclica, pero sólo para \(\rho'\ge3\), por P11 y simplicidad.

En la parte activa de \(H'_5\), quitemos hasta cinco vecinos del x usado en P11, incluidos dos de K, dejando a lo sumo \(3-d\) de sus vecinos activos. El resto es un bosque. Cada componente J de este bosque tiene tamaño a lo sumo \(r'+1\). En efecto \(X'+J\) es 4-degenerado por eliminación de hojas, tiene valor q y en él x tiene grado a lo sumo 3. Su complemento está en \(H'-v\) para \(v\in J\), de manera que es un core óptimo de tamaño al menos c. La desigualdad se sigue de \(|H'|=c+1+r'\).

### Recuento en un prefijo

Sea \(E(l,r,\rho)\) una cota para las aristas sobre K y l vértices más de grado 5 de la misma ala. Aquí r es el exceso de tamaño del marco sobre \(c+1\), sin relación con el desempate de P6. Para \(r=0\) vale la cota de marco mínimo (también si \(H'\) tiene ese tamaño, por el corte óptimo de P11). Tomando z el número de vértices activos entre los \(l+3\), sirven las siguientes expresiones, maximizadas sobre \(3\le z\le l+3\). En ellas \(M=l+3-z\).
\[
 \begin{aligned}
 E(l,0,\rho)&=\max_z\left[\min(21,z+10,\lfloor5z/2\rfloor)+\lfloor M\rho/(1+\rho)\rfloor\right],\\
 E(l,r,\rho)&=\max_z\left[\min(z+14,\lfloor5z/2\rfloor,24+\lfloor (z-5)_+ r/(1+r)\rfloor)
 +\begin{cases}\lfloor M\rho/(1+\rho)\rfloor&\rho<3,\\ M&\rho\ge3\end{cases}\right]\quad(r>0).
 \end{aligned}
\]
La tercera entrada del mínimo de la segunda fila cuenta las incidencias de los hasta cinco vecinos borrados y el bosque restante. Si se borran k, se pierden a lo sumo \(5k-1\) aristas pues dos son adyacentes. La expresión \(5k-1+(z-k)r/(1+r)\) crece con k. El resto de cotas usa que un bosque con componentes de orden hasta \(h+1\) tiene como mucho la fracción \(h/(1+h)\) de aristas por vértice.

En el cruce P11 sean \(l,h\) los números respectivos de bajos y altos en P, y \(k,j\) los correspondientes en \(Q_0=Q\cap R\), contando como bajos los de grado 5 en cada marco. Sea \(d=|Q\cap S|\). Por las incidencias de P11 y \(D^R_{Q_0}\ge d\),
\[
 2l+3\le3h+E(l,0,s-g),\qquad
 2k+3+d\le3j+E(k,g-u,s-u).
\]
Además \(\lambda_P\le l,\ \lambda_Q\le k+d\) por la transferencia de P11. Resulta
\[
 p(Z)+p(W)\le q+17+l+k+d,\qquad
 p(Z)\ge9+l+h+k+j+d.
\]
En particular \(h+j\le8\). Los límites elementales de exceso dan \(l\le3h+14,\ k+d\le3j+14\).

En el cruce también \(p(W)\ge n-|W|+5\) y \(p(W)\ge |W|+1\). Si W contiene un core, al quitar un vértice queda 3-degenerado y su complemento ya es 3-degenerado. Si W es 3-degenerado, al mover el siguiente vértice de A hacia W surge un core. Ese vértice tenía a lo sumo cuatro vecinos en el complemento de W, que queda 3-degenerado tras perderlo. En ambas situaciones los lados tienen orden al menos 5 por \(p(W)\ge q\) y el rango de n. De aquí, con \(\Delta=k+j+d-l-h\), se obtiene
\[
 a\le10+l+k+d-s-\max(0,\Delta-2-s,g-3-s-\Delta).
\]
Supongamos \(n=2a+3+g\ge106\). Escribamos \(t=s-g,\ x=3h+10-l,\ r_0=8-h-j\). Para cada z, \((1+t)\min(21,z+10)\le21+t(z+10)\). Multiplicando la primera cota de prefijo por \(1+t\) y sumando \(t(l+3-z)\) a la contribución activa se obtiene
\[
  (1+t)(2l+3-3h)\le21+t(l+13),\qquad x(t+2)\ge3h+2.
\]
En particular \(x\ge1\). De la segunda cota sólo hace falta \(k+d\le3j+14\). Las dos primeras entradas del máximo de la penalización dan respectivamente \(a\le58-3r_0-x-g-t\) y \(a\le24+8h-2x+r_0\). Por \(2a+g\ge103\), sustituyendo primero la cota superior de g en la segunda,
\[
  2x+g+2t+6r_0\le13,\qquad 16h\ge42+6x+4r_0+2t.
\]
Luego \(x+t\le6\), de donde \(x(t+2)\le x(8-x)\le16\) y \(h\le4\). Con \(h\le3\) se fuerza \(x=1,\ t=r_0=0\), incompatible con ambas cotas sobre h. Con \(h=4\), \(3x+t\le11\) exige \(x\le3\). Para \(x=1,2,3\) la cota conjunta sobre t da \(x(t+2)\le7,12,12\), respectivamente, pero hacen falta al menos 14. Por tanto \(n\le105\).

La comprobación histórica de esta cota se conserva en pruebas/cross_count.py. La función maxlow de ese archivo sigue interviniendo en cálculos posteriores.

## P15. Propagación del déficit de la mitad

Escribimos \(h=h(m),\ q_0=m+6+h\). Todo conjunto 3-degenerado T de tamaño \(t\ge m\) satisface
\[
 p(T)\ge t+6+h .
\]
Basta eliminar hasta m vértices restantes, con a lo sumo tres aristas perdidas por paso. Aplicándolo al exterior de C de P3, que tiene al menos m vértices, obtenemos
\[
 \rho=s-g-h\ge0,\quad k=q-q_0=n-c-m+\rho\ge0.
\]

Se tiene \(a_m=3\). En efecto un máximo X de tamaño \(m-1\) tiene complemento H de grado mínimo 5 con al menos \(8-2\epsilon+2h(m-1)>0\) vértices de grado 5 por P2. Añadir uno de ellos da la igualdad y \(h(m-1)=h\). Llamaremos exacto a X, y también a cualquier conjunto 3-degenerado de tamaño \(t\ge m\) con \(p(X)=t+6+h\).

Desde ese X se puede llegar a un exacto de tamaño \(m+k-1\) añadiendo en cada paso cualquier vértice de grado 5 del complemento actual H. Al llegar, \(|H|=c+1-\rho,\ p(H)=q-1\). Si \(\rho>0\), se puede hacer al menos un paso más. La justificación es la siguiente.

* Mientras H tiene mínimo 5, cada añadido tiene exactamente tres vecinos en X. El nuevo X es 3-degenerado y conserva la igualdad. La población de grado 5 de H es al menos \(2p(H)-2|H|\), positiva al principio y con incremento de cuatro en esta cota por añadido.
* Si dos de esos vértices u y v son adyacentes, \(X+u+v\) tiene valor \(t+7+h\), una unidad por debajo de lo permitido a un 3-degenerado de su tamaño. Contiene un core, y es 4-degenerado quitando primero u y v. Su complemento es 3-degenerado. Por tanto \(t+7+h\ge q\). Antes de \(t=m+k-1\) no hay aristas entre los de grado 5, lo que garantiza que tras cada añadido el complemento sigue teniendo mínimo 5.
* En \(t=m+k-1\), una arista uv de grado 5 obligaría a que \(X+u+v\) fuese un core óptimo entero. Además \(H-u\) es 4-degenerado al quitar v y luego usar la 3-degeneración de \(H-u-v\), y es un core óptimo de tamaño \(c-\rho\). Por tanto \(\rho=0\). En tal caso \(H\) es un marco de P6 con el exterior u agregado a \(H-u\). Si \(\rho>0\), la independencia vuelve a permitir la extensión.

La misma argumentación vale en cada rama de la construcción. El extremo es útil porque, de aparecer una arista en la última capa, los parámetros obedecen \(s=g+h\), y si no aparece se dispone de una capa independiente grande.

## P16. La primera arista aparece en un paso

Aquí usamos \(n\le105\) de P12. Sea X cualquier máximo de orden \(m-1\), con H su complemento de orden \(N=\lceil n/2\rceil+1\le54\). En H denotemos por F la capa de grado 5, y por \(p,b,z\) las cantidades de vértices de grados \(5,7,8\), respectivamente. Pongamos
\[
 D=8-2\epsilon+2h\ge6,\qquad p=D+b+2z .
\]
Si F contiene una arista, P15 da \(k=0\). Si no, afirmamos que **para algún \(x\in F\), la capa de grado 5 en \(H-x\) contiene una arista**.

Supongamos que F y todas esas capas son independientes. Escribimos \(r_w=d_F(w)\). En H, cada vértice de grado 6 toca a lo sumo un elemento de F, pues al borrar uno de dos conservaría una arista en la nueva capa. Sea L el conjunto de los de grado 6 que tocan F, de orden l. Cada elemento de L tiene un único padre en F. Podemos borrar dos vértices cualesquiera \(x,y\in F\) a la vez. Queda grado mínimo 5 en H por la independencia tras el primer borrado, y \(X+x+y\) es exacto.

Toda arista de la capa de grado 5 tras ese doble borrado debe estar en un triángulo de esa capa. En efecto añadir los dos extremos al exacto produce un conjunto que no es 3-degenerado por el cálculo de P15. Su complemento debe ser 3-degenerado. Si no había vecino común de grado 5, tendría mínimo 4, absurdo. El complemento es no vacío en el rango considerado.

1. Un vértice w de grado 7 de H tiene \(r_w\le6\). Si tuviera siete vecinos de F, tras borrar dos de ellos quedaría en la capa de grado 5 y conservaría aristas a los otros cinco. No puede formar con ellos un triángulo pues F es independiente.
2. Una arista de L tiene extremos con padres distintos, pues la capa tras borrar un solo padre es independiente. Borrando ambos padres, la arista ha de estar en un triángulo de la nueva capa. El tercer vértice no puede ser de F, pues los extremos perdieron su única incidencia con F. Tampoco puede ser un vértice de grado original 6, ya que entonces compartiría padre con uno de ellos. Un vértice de grado 8 no baja a 5 en dos borrados. Por tanto
\[
 2e(L)\le\sum_{d_H(w)=7}(7-r_w)(6-r_w).
\]
En efecto, cada arista está entre dos vecinos de L de alguno de esos vértices.
3. Contando aristas de F y luego las incidencias de L que no terminan en F, tenemos
\[
 l=5p-\sum_{d_H(w)\ge7}r_w,\qquad
 5l-2e(L)\le6(N-p-l)+(p-D)-(5p-l).
\]
La última cota cuenta los grados de los vértices de H fuera de \(F\cup L\), restando sus incidencias hacia F. Sustituyendo queda
\[
 \begin{aligned}
 6N &\ge 10(p+l)+D-2e(L)\\
 &\ge 61D+
 \sum_{d_H(w)=7} \big[60-10r_w-(7-r_w)(6-r_w)\big]
 +\sum_{d_H(w)=8} (120-10r_w)\\
 &\ge 61D.
 \end{aligned}
\]
El primer corchete es \((6-r_w)(r_w+3)\). Esto es imposible porque \(6N\le324<366\le61D\).

Así la primera arista se obtiene a más tardar en un añadido, y \(0\le k\le1\). Si \(k=1\), la arista aparece en el extremo de P15 y fuerza \(\rho=0\). Si \(k=0\), ya \(\rho=0\) por \(k=n-c-m+\rho\). En resumen,
\[
 \boxed{c=m+\epsilon-k,\quad g=1-\epsilon+2k,\quad s=g+h,\quad k\in\{0,1\}.}
\]
En particular, en todo óptimo de tamaño c, su exterior D de P3 es exacto, y al retirar cualquier vértice de grado 3 de D se llega a un conjunto exacto de tamaño \(m-1+k\). Para \(k=0\) dicho conjunto es un máximo de tamaño \(m-1\). Para \(k=1\) es un máximo de tamaño m.


### Aplicación dos tamaños antes

En el cálculo de las incidencias de P16 basta partir de un máximo de tamaño \(t\in\{m-3,m-2\}\) tal que \(h(t)=h\), y suponer que la capa de grado 5 y las que resultan de un borrado de la capa son independientes. Tras dos borrados hay mínimo 5 en el resto y el conjunto ampliado es 3-degenerado. Tras otros dos añadidos en una arista se supera la cota de densidad de P15, pues \(t+4\ge m\). Por ello el argumento da \(61D\le6N\) sin cambio, con \(D=12+2h-4(m-t)-2\epsilon\).

Siempre \(h(m-2)=h\), pues \(D\) en P2 para ese tamaño es positivo. Si \(k=1\), la independencia tras un borrado se cumple también desde \(m-2\), pues una arista en cualquier máximo de \(m-1\) daría \(k=0\). Por tanto
\[
 61(4-2\epsilon+2h)\le6(m+\epsilon+2).
\]
Esto exige \(h\le\epsilon\), y \(n\ge37\) en orden impar o \(n\ge78\) en orden par.

Desde \(m-3\) la independencia en ambos pasos está garantizada por P2. Si \(h(m-3)=h\), obtenemos \(61(2h-2\epsilon)\le6(m+\epsilon+3)\). En caso de desigualdad de déficits, todo máximo de \(m-3\) tiene complemento de mínimo al menos 6 y \(h(m-3)\le\epsilon\). Su grado medio es a lo sumo \(6+2/(m+\epsilon+3)\), así que hay un vértice de grado 6 y el déficit crece a lo sumo en uno. Concluimos \(h\le2+\epsilon\), y si hay igualdad se necesita \(n\ge76-\epsilon\).

### Árboles

En el marco mínimo de P6 cualquier componente árbol F de \(H_5\) es un aislado. En efecto el exterior X tiene orden \(m-1+k\) y es exacto. Si F tuviese al menos dos vértices, \(X+F\) sería 3-degenerado por P9 y de orden al menos m, pero contradice P15 porque \(e(X+F)=3|X+F|-6-h+e(F)\). En el marco ajustado de P11 una componente inactiva F tiene a lo sumo \(r=g-u\) aristas. La misma cuenta usa que su exterior tiene tamaño \(m-1+k-r\) y déficit \(h+r\). Si el conjunto ampliado aún tiene menos de m vértices, basta \(e(F)\le |F|\le r\).


### Actualización del cálculo P12

Para \(n\ge37\) sigue siendo válido que todo conjunto de hasta 14 vértices es 3-degenerado. Se pueden usar \(E(l,0,0)\) y \(E(k',g-u,g-u)\) en el recuento, con \(k'\) el número de bajos del segundo prefijo. Se aplica P15 a Z si tiene al menos m vértices, y \(p(Z)\ge q\) si no. En ambos casos \(p(Z)\ge9+t+h\). Para W la penalización mínima sobre q es \(\max(0,\Delta-2-g,-3-\Delta)\), pues cuando una de las dos expresiones es positiva el lado correspondiente tras quitar a lo sumo un vértice tiene tamaño al menos m y se usa P15. Así los dos números de altos suman a lo sumo \(8-h\). El cálculo actualizado de pruebas/profile_bound.py da \(n\le98\), con la tabla de supervivencia en datos/profile_bound.log. En particular \(h\le2\) si \(k=0\) y \(h\le1\) si \(k=1\).

### Estabilidad de los máximos en el tamaño determinante

Sea \(t_0=m-1+k\). Todo máximo X de ese tamaño que sea 3-degenerado tiene complemento H de grado mínimo 5. Para \(k=0\) es P2. Para \(k=1\) tomamos un x de grado propio a lo sumo 3. Por \(a_m=3\) su grado interno es 3 y \(X-x\) es máximo de orden \(m-1\). En \(H+x\) la capa de grado 5 debe ser independiente por \(k=1\), y x pertenece a ella. Al retirar a x queda mínimo 5 en H.

Cada vértice x de grado propio 3 en X permite el intercambio con cualquier vértice v de grado 5 en H no adyacente a él. El nuevo máximo sigue siendo 3-degenerado, pues v tiene tres vecinos en \(X-x\). Para todos estos máximos se tiene \(p(H)=q-1\). Toda arista de la capa baja da un marco mínimo como en P15. Si no hay aristas, la capa baja es independiente. En particular el control de triángulos es válido aun en los intercambios con vértices aislados de la capa.

## P19. Pérdida máxima hasta un subgrafo de mínimo 5

Sean X y H del marco mínimo de P16, \(N=c+1,\ s=g+h\). Todo \(J\subseteq H\) no vacío de grado interno mínimo 5 satisface
\[
 N-|J|\le \left\lfloor\frac{N-6-2s}{5}\right\rfloor .
\]
En efecto, para J propio, su exterior es 3-degenerado y tiene tamaño al menos m. Por P15, \(3|J|/2\ge p(J)\ge n-|J|+6+h\). Al sustituir \(n=2N-3+g\) queda la fórmula. El caso J=H es directo de la suma de grados de H.

Si un vértice de grado 5 es aislado dentro de esa capa, se puede quitar, manteniendo el mínimo 5 y haciendo crecer el exterior con exactamente tres contactos. Podemos iterar mientras haya tales aislados, a lo sumo las veces indicadas. En cualquier punto el exterior es 3-degenerado con \(p=t+6+h\), siendo t su tamaño. En la capa de grado 5 restante, **toda arista está en un triángulo de la propia capa**. Al añadir los dos extremos al exterior sube el semicorte en uno, con tamaño nuevo al menos m. Así se viola el límite de P15 para un 3-degenerado y el resto ha de ser 3-degenerado. Sin un vecino común de grado 5, ese resto tendría mínimo 4, una contradicción.

En particular si \(5\le N-6-2s<10\), al quitar cualquier aislado v de la capa baja original, la nueva capa no tiene aislados. Dos aislados originales distintos v y w tienen al menos dos vecinos comunes de grado 6 que son adyacentes entre sí. En efecto w debe pertenecer a un triángulo de la nueva capa y sus vecinos allí sólo pueden ser vértices que bajaron de grado 6 al perder a v. Además, para **cada** vecino común de grado 6 ha de existir otro unido a él y a los dos aislados, por la misma propiedad aplicada a la arista que forma con w.

## P20. No hay salto de déficit en el tercer nivel

Para \(27\le n\le98\) se tiene \(h(m-3)=h\). Supongamos que no. Sea U máximo de tamaño \(m-3\) y \(J=V-U\). La prueba de P16 da que el mínimo de J es 6, \(h(m-3)=h-1\) y el exceso sobre grado 6 es \(2\epsilon-2h(m-3)\le2\). Sea F el conjunto de sus vértices de grado 6 e Y el resto, de tamaño a lo sumo dos. Entonces \(|F|\ge m+\epsilon+1\ge15\) (el último mínimo usa \(n\ge27\)).

Para cada \(v\in F\), \(U+v\) es máximo de orden \(m-2\). Por la independencia de la capa baja en su complemento, F no tiene triángulos. Para toda arista vw de F, \(U+v+w\) es máximo de orden \(m-1\). Si los extremos no tienen un vecino común de grado 7 en J, la nueva capa baja está en F. Toda arista de esa capa exigiría un triángulo en ella por P15, imposible. Por tanto **ningún ciclo de cuatro en F pasa por tal arista**, pues sus otros dos vértices serían bajos adyacentes.

Sea \(B=N_J(Y)\cap F,\ C=F-B\). C es independiente. En efecto, a partir de una arista vw en C, ni tras quitar v y w ni al quitar además un vértice bajo sería posible que un miembro de Y tuviera grado 5. Cada capa baja estaría en F y tendría que ser independiente por la propiedad de triángulos aplicada a esos exteriores exactos. Esto contradice P16, que obliga a una arista en la primera capa o en alguna de las siguientes tras un paso.

Cada vértice de C tiene seis vecinos en B y \(|B|\le14\). Contando las plazas en B sale \(6|C|\le5|B|\), de donde \(|F|\le25\). Si \(v\in C\), sus seis vecinos tienen grado al menos 4 en F. Como no hay en F triángulo ni ciclo de cuatro por v, sus vecinos distintos de v son disjuntos y exteriores al primer entorno. Se sigue \(|F|\ge1+6+6\cdot3=25\). La igualdad obliga a que los seis vecinos de v vean cada uno a dos vértices de Y. De las catorce incidencias disponibles hacia F quedarían a lo sumo dos y tendríamos \(|B|\le8\), imposible. Luego C es vacío, lo que contradice \(|F|\ge15\).

En particular, \(61(2h-2\epsilon)\le6(m+\epsilon+3)\) sin necesidad de separar saltos. En todo máximo de orden \(m-2\) el grado mínimo es tres. En uno de orden \(m-1+k\) los primeros \(2+k\) pasos de todo orden de eliminación con a lo sumo tres vecinos posteriores tienen grado exactamente tres, siempre que sea 3-degenerado.

## P21. El cuarto nivel tampoco permite un salto

Para \(27\le n\le98\) también \(h(m-4)=h\). Si hay salto, necesariamente \(h\ge1\) y \(n\le89\) por P16. Tomemos un máximo U de tamaño \(m-4\), \(J=V-U\). No puede haber grado 5 en J por P2 y P20. El exceso de grados sobre seis es
\[
 D=4+2\epsilon-2h(m-4)\le6 .
\]
Hay vértices de grado 6, así que \(h(m-4)=h-1\). Escribamos \(F=J_6,\ Y=J-F,\ z=|J_8|,\ f=|F|=m+\epsilon+4-D+z,\ b=e(Y)\). Para todo \(S\subseteq J\), \(1\le |S|\le4\), P20 da
\[
 e(S)\le \sum_{v\in S}(d_J(v)-5)-1.
\]
Luego F no tiene triángulos ni ciclos de cuatro, y ningún vértice de \(J_7\) ve tres vértices consecutivos de un camino en F.

Todo ciclo C de longitud cinco o seis en F es inducido. Al añadirlo a U obtenemos un conjunto de tamaño al menos m con una arista más de lo que permite P15 para un 3-degenerado. Por tanto **hay que poder eliminar todo \(J-C\) con grados a lo sumo tres**. Fuera de C un vértice de F ve a lo sumo uno de un pentágono, o dos de un hexágono, pues de lo contrario habría triángulo o cuadrado. Así el primer paso requiere en Y un vértice que vea al menos cuatro del ciclo si tiene grado 7, o cinco si tiene grado 8. Para cinco sólo cabe el segundo caso por la restricción de triples consecutivos.

En un grafo de cintura al menos cinco con a lo sumo ocho vértices se pueden borrar a lo sumo tres aristas y dejar un bosque. Basta considerar la componente cíclica, necesariamente única. Si tiene p vértices, no hay más de \(\lfloor p\sqrt{p-1}/2\rfloor\) aristas contando los vértices a distancia uno y dos desde una raíz media. Para \(5\le p\le8\) basta dejar un árbol generador. Por ello, usando los vecinos en F de cada vértice de \(J_8\), podemos borrar a lo sumo \(3z\) aristas de F y obtener un grafo R de cintura al menos seis, de grado medio al menos
\[
 d=6-(7D-2b)/f .
\]
En efecto hacia Y van \(7D-6z-2b\) aristas. Cuando \(d>2\), las cotas de Moore para cintura seis y siete respectivamente son
\[
 M_6(d)=2(1+(d-1)+(d-1)^2),\qquad M_7(d)=1+d+d(d-1)+d(d-1)^2 .
\]
Se justifican quitando primero los vértices de grado a lo sumo uno como en P8. Para cintura siete, por cada raíz todos los extremos de recorridos sin retroceso de longitud a lo sumo tres son distintos. Promediamos por raíz y usamos la cuenta de P8 a cada longitud. Para cintura seis, desde los dos extremos de una arista arrancamos dos árboles de profundidad dos sin reutilizar esa arista. Son disjuntos y sin colisiones por la cintura. El promedio por arista usa los recorridos de longitudes uno, dos y tres divididos por el número de aristas sin orientar.

La prueba aritmética en pruebas/jump4.py, con \(27\le n\le89\) y \(h(m-4)=0,1\), siempre da \(d>2\). La condición \(f\ge M_6(d)\) deja sólo \(D=6\) y las opciones
\[
 42\le f\le46\qquad\text{o}\qquad
 (f,z,b)\in\{(12,0,0),(12,0,1),(13,0,0),(13,1,0),(14,0,0),(14,1,0),(14,2,0)\}.
\]

**Órdenes grandes de F.** Tras pelar R hasta mínimo dos hay \(42\le p\le46\) vértices, pues \(d\ge5\) y \(M_6(5)=42\). Hay al menos \(80p\) recorridos sin retroceso de longitud tres por P8. Sólo pueden unir pares ordenados a distancia tres, a lo sumo \(p(p-1-5^2)\le20p\) por el recuento de los dos primeros niveles. Dos recorridos distintos entre el mismo par forman un hexágono por la cintura. Si los recuentos por par son \(r_i\), cada hexágono se cuenta doce veces en \(\sum r_i(r_i-1)\). Por Cauchy hay al menos \(80p(4-1)/12\ge840\) hexágonos.

En cambio, para cada hexágono de F el primer vértice de Y en la eliminación anterior debe ver, en el orden cíclico \(a,b',c,d',e,f'\) elegido convenientemente, a \(a,b',d',e\). Para grado 7 las dos omisiones han de estar opuestas, y para grado 8 se puede completar la omisión a dos opuestas. Fijado el vértice de Y basta elegir dos aristas disjuntas entre sus vecinos y una de dos formas de enlazar sus extremos mediante dos caminos de longitud dos. Cada camino queda determinado por no haber cuadrados en F. Hay a lo sumo diez aristas entre los vecinos por el recuento de cintura cinco ya usado. Por tanto hay a lo sumo \(6\cdot2\binom{10}{2}=540\) hexágonos. Contradicción.

**Órdenes pequeños con \(z>0\).** Tenemos \(b=0\) y \(z\le2\). Un pentágono exige dos vértices de grado 8 que lo vean entero. En efecto el primer eliminado tiene ese tipo y después de quitarlo los de F aún tienen grado al menos 4 y los de Y no perdieron nada en ese paso. Para \(z=1\) no hay pentágonos. Para \(z=2\) basta hacer una sola vez la supresión de tres aristas en el vecindario de uno de los dos. En ambos casos queda un grafo de cintura seis o superior con media al menos \(6-36/f\), contradiciendo \(M_6(6-36/f)>f\).

**Órdenes pequeños con \(z=0\).** No hay pentágonos. Si hubiera un hexágono, numérese \(0,\ldots,5\) cíclicamente de manera que un vértice y de Y viera \(0,1,3,4\). Tras añadir a U los vértices de cualquier camino de tres vértices en F se obtiene un máximo de tamaño \(m-1\). Su capa complementaria de grado 5 debe triangular todas sus aristas. Los miembros de esa capa procedentes de F son independientes, pues en otro caso cerrarían con el camino un ciclo de longitud a lo sumo cinco.

Al añadir \(0,1,2\), tanto y como 3 están en la capa y son adyacentes. El triángulo requiere un vecino de y en Y que vea a 3. Es único, digamos w, porque \(b\le1\). Al añadir \(1,2,3\) se requiere por lo mismo que w vea a 0 y a 4. En particular y y w comparten los vecinos adyacentes 3 y 4. Al añadir sólo 3 y 4 a U queda un máximo de tamaño \(m-2\) en cuyo complemento y y w son bajos adyacentes, prohibido por P2. Sin hexágonos, la cintura mínima siete de F contradice \(M_7(6-42/f)> f\). Esto concluye P21.

## P22. Bosque de ajustados en la familia de óptimos

Si \(g=0\), en cada óptimo mínimo C de P3 el conjunto \(U=C_4\) induce un bosque sin aislados, de dos a cinco vértices. Ya se sabe todo salvo la ausencia de ciclos. Un ciclo sobre \(i\le5\) vértices de U permite quitar esos vértices perdiendo a lo sumo \(3i\) aristas. Pero \(e(C)=3|C|-5-h\) por \(c=m+1\) y \(q=q_0\). Lo que queda tiene tamaño entre \(m-4\) y \(m-2\) y supera en una arista el máximo de P21. Así, cada enlace \(G[N_L(v)]\) de la capa activa de P6 es de este tipo.

Con \(D=V-C,\ Y=D_3\) y \(Z_u=D_4\setminus N(u)\), al pasar al óptimo \(D+u\) resulta
\[
 U'=\{u\}\cup Y\cup Z_u,\qquad Y'=N(u)\cap U .
\]
En particular Y es independiente y los arcos de transición \(C\mapsto D+u\) entre óptimos mínimos se emparejan por inversión. Sumando sobre todos estos C,
\[
 \sum_C |U||Y|=\sum_C 2e(U),\qquad
 \sum_C\sum_{u\in U}|Z_u|=\sum_C \bigl(|U|(|U|-1)-2e(U)\bigr).
\]
La primera identidad suma las cardinalidades de \(Y'\). La segunda usa las de \(U'\) y la primera. Cuando \(g>0\), ni la inversión dentro del mismo tamaño ni esta prueba de aciclicidad se han supuesto.

## P23. Tres padres comunes y exclusión del caso de seis

Usamos la situación de conteo de P16. El complemento J de un exterior exacto (un máximo de tamaño t con \(p=t+6+h\), por P21) de orden \(m-3\) o \(m-2\) tiene mínimo cinco y tanto su capa de grado 5, denotada F, como la que resulta de quitar un miembro cualquiera de F son independientes. En el caso \(m-2\) esta segunda independencia se aplica cuando \(k=1\). Escribimos \(r_w=|N(w)\cap F|\) para cada vértice de J. Cada vértice de grado seis tiene a lo sumo un vecino en F.

Para cualquier vértice w de grado 7 y cualesquiera tres vecinos distintos \(a,b,d\) en F, hay **otro vértice de grado 7, adyacente a w y a los tres**. En efecto al quitar a,b, la arista wd está en un triángulo de la nueva capa de grado 5, por P16. El tercer vértice no puede ser de F ni de grado 6 por las independencias, ni de grado 8. Si \(r_w\ge4\), hay un vecino de grado 7 adyacente simultáneamente a todos sus vecinos de F. Si no, eligiendo un vecino omitido por cada uno de los a lo sumo tres candidatos y completando la elección hasta tres, contradiríamos la propiedad anterior.

Se deduce \(r_w\le5\). P16 excluyó siete. Para seis resultan dos vértices adyacentes w y u de grado 7 con exactamente los mismos seis vecinos en F, de conjunto S. Ningún otro vértice de grado 7 puede ver tres de S. Su compañero para esos tres no sería w ni u, pues éstos están saturados. Junto con las dos parejas esos tres vértices formarían un core de orden siete, prohibido por masa.

Al añadir S y los dos vértices w y u al exterior se forma un conjunto que contiene un core. Cada uno de S aporta tres aristas hacia el exterior, w y u una cada uno y hay 13 aristas entre los ocho. Se excede así el límite de P15. Por ello el resto en J debe ser 3-degenerado. En el primer paso de eliminación sólo cabe un z de grado original 8 que vea al menos cinco de S. Los de grado 5 no ven nada de lo retirado, los de grado 6 a lo sumo uno y los de grado 7 a lo sumo dos. En el paso siguiente tampoco basta ninguno de esos tres tipos. Si otro de grado 8 ve al menos cinco de S, comparte al menos cuatro con z, formando con w, u y esos cuatro un core de orden ocho. Si ve sólo cuatro necesita ver a z, y los tres o más vecinos comunes en S dan de nuevo un core de orden siete con las dos parejas. El resto tiene al menos dos vértices antes de empezar por \(n\ge27\). La contradicción demuestra la cota.

### Estrellas óptimas

Si el exterior exacto U tiene tamaño \(m-3+k\) (con \(k=0,1\) de P16), se cumplen las hipótesis de P23. Para \(w\in J_7\) y un subconjunto I de al menos tres de sus vecinos en F, \(U+w+I\) es el lado core de un corte óptimo de valor q. En efecto es 4-degenerado quitando primero I, luego w y después U. Tiene semicorte \(p(U)+3=q\), pues w aporta una arista hacia U y cada miembro de I aporta cuatro hacia U y w. Como \(|U+w+I|\ge m+1+k\), P15 obliga a que contenga un core. Su complemento es 3-degenerado, luego se aplica P3. La misma cuenta en \(m-3\) cuando \(k=1\) excluye todo vértice de grado siete con tres vecinos de grado cinco.

Si w y u de grado 7 comparten cinco vecinos S de F y son adyacentes, entonces todo \(x\in U_3\) que no ve a ninguno de ellos debe ver al menos cuatro de S. En efecto, por la estrella óptima, para cualquier terna I de S necesita ver al menos uno. Si viera exactamente uno de I sería ajustado, adyacente a uno de los ajustados de I. El exterior tiene a u de grado tres y P5 exigiría \(xu\). Así toda terna interseca su vecindario en al menos dos elementos.

## P24. Dos ajustados en algún óptimo cuando \(g=0\)

Para \(27\le n\le98\) y \(g=0\), el mínimo r de P6 es exactamente dos. Más precisamente, desde todo marco mínimo cuya capa activa no tiene grado dos se llega a uno que sí lo tiene al cambiar de ala por triángulos de P7 a lo sumo dos veces.

Sea F la unión de las componentes activas de \(H_5\), con \(\delta(F)\ge3\). En este apartado todos los grados y triángulos en F se consideran dentro de F. Por P22 los vecinos de cada vértice inducen un bosque sin aislados. Para \(T\subseteq F,\ |T|=t\ge2\), si contiene una arista, \(H-T\) es 3-degenerado. Cuando queda orden al menos tres se obtiene
\[
 e(T)\le2t-3+h
\]
al sustituir \(e(H-T)=e(H)-5t+e(T)\). Para \(2\le t\le6\) la cota es \(2t-3\) por P21, pues \(|H|=m+2\). Si en el primer cálculo sólo quedan dos vértices, entonces \(t\ge13\) y la cota \(e(T)\le2t-1\) sigue de P12 si es aplicable, o directamente de una cubierta de cinco vértices que no tiene aislados y da a lo sumo \(25-3=22\) aristas. Con menos de dos restantes se violaría \(|F|\le13\).

Sea \(x\in X_3\), que existe por P16. El conjunto \(S=N(x)\cap F\) es una cubierta sin aislados por P6. El siguiente recuento finito usa sólo la estructura local. Sean z el orden de F, \(\mu(uv)\) el número de vecinos comunes de una arista de F, y \(\alpha(K)=\sum_{uv\in E(K)}(\mu(uv)-1)\) para cada triángulo. El máximo de \(\alpha\) se toma entre todos los triángulos de F.

| \(|S|\) | z | \(e(F)\) | máx. \(\mu\) | máx. \(\alpha\) | registros |
|---:|---:|---:|---:|---:|---:|
| 5 | 7 | 12 | 2 | 2 | 270 |
| 5 | 8 | 14 | 2 | 2 | 210 |
| 5 | 8 | 15 | 2 | 2 | 300 |
| 5 | 9 | 17 | 2 | 2 | 120 |

Para reproducir el recuento, pruebas/forest_cover.py lista todos los grafos etiquetados sin aislados en S de orden de dos a cinco. Cada otro vértice da una fila de entre tres y cinco vecinos en S, sin más aristas, de modo que basta tomar multiconjuntos de filas. Se exige que cada fila induzca un bosque sin aislados. Durante la adición se excluyen sólo grados mayores que cinco y ciclos en los entornos. Se ensayan los prefijos de todos los tamaños hasta 13 inclusive, exigiendo grado mínimo tres, triángulo en cada arista y las cotas \(e(F)\le2z-1,\ e(T)\le2t-3\) para \(2\le t\le6\) en el resultado. No hay cociente por permutaciones de S. Registro en datos/forest_cover.log.

Por P7, para cualquier triángulo K de F, la unión de X con K es otro marco mínimo con K activo. En efecto los grados de los tres en ese marco son cinco y cada par junto a X da un core óptimo de tamaño c. Ningún vértice exterior a un triángulo de F puede ver sus tres miembros dentro de F, por el bosque de P22. Por tanto \(\alpha(K)\) cuenta los vértices de F fuera de K que tienen dos vecinos en él.

Si dos vértices distintos de \(X_3\) omiten al mismo vértice v de F, elijamos un triángulo por v. Ambos ven los otros dos vértices por la cubierta. Pertenecen a la capa activa del marco opuesto con grado interno cinco en ese marco. La arista opuesta a v en el triángulo tiene al menos tres vecinos comunes en la capa, así que por la tabla esa capa activa tiene grado mínimo dos.

Si no hay tal omisión, dos vértices cualesquiera de \(X_3\) junto con F formarían un core. Cada uno ve cinco vértices de F por la tabla y cada vértice de F gana al menos un vecino. Es imposible pues el core tendría orden \(z+2\) y al menos \(e(F)+10\) aristas, más de \(5(z+2)-n-6\) en cada fila. Así \(|X_3|=1\). Elijamos K con \(\alpha(K)=2\). En el marco opuesto esos dos vecinos de pares distintos de K pasan a ser dos vértices de grado tres del exterior \(H-K\). Si la nueva capa activa tuviera mínimo tres, se les aplicaría la misma alternativa. No pueden tener una omisión común en K por \(\max\mu\le2\) de F, pero podrían omitir a un vértice de la nueva capa ajeno a K. En este último caso la conclusión obtenida hasta aquí permite un segundo cambio de ala. En particular la hipótesis global \(r\ge3\) es imposible.

## P25. Coste de los bajos aislados en un prefijo

Sea H un marco mínimo con exterior X del tamaño \(t_0\). Denotemos por F la parte activa de la capa de grado cinco, de tamaño z y con \(e_F\) aristas. Los demás bajos son aislados en la capa. Sea Q un prefijo de dos vértices en una eliminación de X de grado a lo sumo tres. Escribamos b para el número de vecinos de Q en \(H-F\). En el orden de eliminación de \(A=H-K\) de P11 consideremos un prefijo con j altos, l bajos, de los que i son aislados. Sea \(\eta\) el número de sus altos de grado al menos siete en H.

Al quitar Q de X queda un máximo de tamaño \(m-3+k\) por P20. En \(J=H+Q\) cada vértice de grado seis tiene a lo sumo un vecino de grado cinco, por P23. Todo aislado del prefijo en A requiere al menos dos incidencias desde altos anteriores, pues los aislados no ven a ningún bajo, incluidos los tres de K. Si no está tocado por Q y el alto es de grado seis en H y tampoco está tocado por Q, ese alto no puede proporcionar una segunda incidencia a un aislado no tocado. Un alto excepcional da como máximo tres incidencias por el orden de eliminación. Descontando también dos por cada aislado tocado resulta
\[
 2i\le j+2\eta+2b,\qquad
 l-\eta\le z-3+\lfloor j/2\rfloor+b. \tag{6}
\]

Si un alto de grado seis en H tiene dos vecinos aislados, hay otro alto de grado seis que ve al primero y a los dos. Esto no requiere el límite numérico especial de P19. Basta borrar uno de los dos aislados y aplicar la propiedad de triángulos de P19 a la arista del alto con el otro aislado. Por tanto cada alto de grado seis del prefijo con al menos dos sucesores aislados en él exige una arista hacia otro alto. El extremo anterior de esa arista está en el prefijo, y consume una de sus tres plazas hacia sucesores. Hay al menos \((2i-j-2\eta)_+/2\) altos de este tipo, y una arista sólo puede servir de testigo para dos. El recuento de P12 mejora a
\[
 2l+3+\left\lceil(2i-j-2\eta)_+/4\right\rceil\le 3j+e_F. \tag{7}
\]
En particular para estimar \(\lambda_P\) se puede usar \(l-\eta\) en vez de l, estimando \(i-\eta\) por abajo con \(l-\eta+3-z\). El tamaño original del prefijo sigue siendo \(l+j\).

Si hay dos o más vértices en \(X_3\) se pueden elegir dos de ellos para Q por P20. Si los tamaños de las dos mayores cubiertas que suministran son \(s_1,s_2\), tenemos \(b\le10-s_1-s_2\). Si hay sólo uno, x, el segundo paso se hace con un vecino de x de grado cuatro original en X. Se tiene \(b\le9-s_1\), que mejora a \(9-s_1-\tau\) si \(g=0\), donde \(\tau\) es el número mínimo de vértices que cortan todos los triángulos de F. En este caso P7 exige que el vecino de x tenga al menos una incidencia con cada triángulo.

### Aplicación cuando g es nulo

Para \(g=0\) todo triángulo K de F da un marco opuesto con el mismo parámetro al aplicar P7. Se puede aplicar P25 a ambas alas. Sea \(j_*=j+\eta,\ l_*=l-\eta\). Estos valores preservan el tamaño total y dan \(\lambda_P\le l_*\). Se usa en la otra ala la misma contabilidad. Por P16 el total de los dos \(j_*\) es a lo sumo \(8-h\). En (6) y (7) sigue siendo válido sustituir j por \(j_*\) y l por \(l_*\), eliminando \(\eta\) y tomando \(i_*=(l_*-z+3)_+\) en el término de pérdida, ya que el nuevo término no supera al original. Si \(l_*<0\), su cota superior por un máximo no negativo es inmediata. Nunca hace falta considerar \(l_*>31\), por (7).

El cálculo en pruebas/pairlimit.py recorre el catálogo de capas activas de P24 permitiendo también grado dos. A continuación se explican el dominio y los filtros del cálculo. Se usan sólo para \(n\ge37\).

* Se genera cada grafo etiquetado de cubierta con todas las filas posibles como en P24. En pruebas/linkcatalog.py la función canon devuelve una permutación de un grafo de entrada, mediante refinamiento de colores, individualizaciones y permute. Basta que el resultado sea una permutación, ya que se conservan todos los resultados distintos. No se suponen únicos los representantes. La ejecución con fresh=True regenera las capas. Para cada subconjunto de t bajos activos con \(t\ge2\) se exige a lo sumo \(2t-3+h\) aristas, y a lo sumo \(2t-3\) si \(t\le6\), por el mismo argumento de P24.
* En pruebas/linkprop.py, cada estado consta de una capa activa F y el multiconjunto de las cubiertas \(S_x=N(x)\cap F\) para \(x\in X_3\). Hay entre uno y cuatro de esos vértices, pues cada uno tiene al menos dos incidencias con K y hay nueve. Son independientes por P20, pues de ser dos adyacentes, al retirarlos de X sólo se perderían cinco aristas. Ningún bajo aparece en más de tres cubiertas. Si al agregar una subfamilia a F se detecta un core de t vértices con más de \(5t-37-6\) aristas, se descarta, por la cota de masa con el recuento real de aristas.
* Por un triángulo K escribimos, para cada \(v\in K\), una matriz binaria. Sus filas son los vecinos comunes en F de los otros dos vértices del triángulo, exceptuado v. Sus columnas son los x que omiten v en su cubierta. Las entradas son las adyacencias. Las filas corresponden a vértices que no ven a v por P22. Al cambiar al marco opuesto, las columnas se convierten exactamente en las filas nuevas. En efecto x tiene en \(K+X\) grado cinco y ve a los otros dos, y todo vértice de ese tipo tiene grado tres en X. El mismo argumento en sentido inverso identifica las nuevas columnas. Las tres matrices del marco opuesto son por tanto las transpuestas, salvo permutaciones de filas, de columnas y de los tres índices. Ésta es la comprobación de signature y rev.
* Para \(0\le j_*\le8\), cada estado calcula el máximo \(L(j_*)\) de \(l_*\) que cumple las dos cotas anteriores. Sea R el perfil análogo de un estado opuesto. P16 requiere, con \(a=m-1\), que
\[
 a\le\max_{i+j\le8-h}\left(10+L(i)+R(j)-h-
       \max(0,R(j)+j-L(i)-i-2,L(i)+i-R(j)-j-3)\right).
\]
Los dos índices son no negativos. La expresión dentro del primer máximo no decrece al sustituir las cantidades de bajos por sus cotas. En la otra dirección debe satisfacerse también la relación con los dos perfiles intercambiados.
* Se descarta un estado si para algún triángulo no le queda ningún estado opuesto con las matrices y cotas necesarias. Se repite hasta estabilizar. Ninguna iteración puede excluir un marco real de un contraejemplo, por inducción.

En datos/pairlimit.log se obtienen respectivamente \(n\le67,63,59\) para \(h=0,1,2\), con revisión independiente en A11.

### Intercambio en la capa

Sea x un vértice de \(X_3\) y \(v\in F-S_x\). El intercambio de P16 da un nuevo marco mínimo, pues los antiguos vecinos de v en F siguen siendo bajos y ahora son vecinos del nuevo bajo x. El exterior es \(X'=X-x+v\). Todos los demás vértices de \(X_3\) que omitían v siguen en \(X'_3\), junto con v. Los de \(X_3\) que veían a v dejan de tener grado tres. También se incorpora a \(X'_3\) cada vecino de x de grado cuatro en X que no vea a v.

La relación de incidencia entre \(N_F(v)\) y los bajos de F distintos de v omitidos por x se conserva, prescindiendo de las filas nulas. En efecto los segundos que tocan al primer conjunto continúan bajos y activos. En el sentido inverso cualquier vértice de la nueva capa omitido por v y que toque ese primer conjunto ya estaba en F, pues no ha perdido ninguna arista al quitar a v. La gráfica inducida por \(N_F(v)\) tampoco cambia. El número de cubiertas que omiten v coincide con el de las que omiten x tras el cambio, por la descripción de \(X'_3\).

Si \(|X_3|=1\), elijamos un vecino y de x de grado cuatro en X, que existe por P20. Para cada v del intercambio, si ningún estado con al menos dos cubiertas conserva las incidencias anteriores y la cantidad de omisiones, entonces y debe ver a v. Todos estos v deben caber por tanto en un conjunto de a lo sumo cuatro vértices de F que toque todos sus triángulos, por P7. Se puede aplicar este filtro después de cada iteración anterior.

Para un u de \(X_3-x\) que omita a v, su nueva cubierta tiene tamaño a lo sumo
\[
 5-\left|(S_u\cap S_x)\setminus N_F(v)\right|.
\]
En efecto, cada uno de esos vecinos deja la capa de grado cinco. En el nuevo marco los vértices de grado tres que omiten x, aparte de v, son exactamente estos u. Sus tamaños de cubierta, ordenados, deben respetar las cotas también ordenadas del estado anterior. Esta restricción se comprueba conjuntamente con el filtro precedente en pruebas/linkfinal.py.

Se ejecuta la construcción desde cero en esa versión, usando como cálculo preliminar el de pruebas/linkprop.py y probando de mayor a menor todos los tamaños a desde 41, suficientes por P16. Se obtiene el registro datos/linkfinal.log y la cota, en el caso \(g=0\),
\[
 n\le63-4h .
\]
En particular, en el mayor tamaño que deja cada cálculo sólo sobreviven cuatro estados con una sola cubierta cada uno. Estos estados no son grafos testigo, sólo posibilidades de la reducción.

## P27. Acoplamiento entre la población y el cruce

Para \(g>0\), sin enumerar los estados, se puede usar (7) con \(z=13,e_F=21\) en el marco mínimo si \(n\ge37\). Tras el cambio \(j_*,l_*\) de P25 basta exigir
\[
 2l_*+3+\lceil (2(l_*-10)-j_*)_+/4\rceil\le3j_*+21 .
\]
Los máximos para \(j_*=0,\ldots,8\) son \(9,10,11,13,14,15,17,18,19\). Cuando \(u=g\) se aplica también al marco ajustado, incluyendo el sumando d por el déficit del orden restringido. En los demás casos se conserva P16 en el lado ajustado. El recuento en pruebas/profile25.py da \(n\le94\) antes de usar la población de los dos pasos anteriores.

Tomemos ahora el exterior exacto de tamaño \(m-3+k\) que se obtiene quitando los dos primeros vértices de X en un orden de eliminación como en P25. Su complemento J tiene tamaño \(N+2\), mínimo cinco y p vértices de grado cinco. Con B y Z el número de grados siete y ocho en J, pongamos
\[
 D=4k+2h-2\epsilon,\qquad p=D+B+2Z .
\]
Al volver de J a H se retiran dos vértices de grado cinco en ese momento, siempre sin bajar del grado cinco, por P16. Cada retirada aumenta la población baja a lo sumo en cuatro. Por tanto
\[
 l_*\le |H_5|-3\le p+5. \tag{8}
\]

Por otra parte en la contabilidad de P16 el aporte de cada vértice de grado siete al término de error por aristas en L se puede reducir. El tercer vértice que se usa para contar una arista de L necesita al menos dos padres, así que para \(r_w=0,1\) no hay aporte. Para \(r_w\ge3\), al menos uno de los vecinos que no son padres tiene grado siete por P23. Se pueden usar por tanto los aportes \(0,0,20,6,2,0\) para \(r_w=0,1,2,3,4,5\), respectivamente, al límite superior para \(2e(L)\). No hay \(r_w\ge6\). El coeficiente neto \(60-10r_w\) menos ese aporte es siempre al menos diez. Cada vértice de grado ocho aporta al menos \(120-10\cdot8=40\) a la cota inferior. Así
\[
 6(N+2)\ge61D+10B+40Z\ge61D+10(p-D).
\]
Esto acota p tanto si D es positivo como si no.

Combinando ambos límites en pruebas/profile27.py, el registro datos/profile27.log deja, cuando \(g>0\), únicamente \(k=0,\ g=1,\ h=0,1,\ n\le90-6h\) o \(k=1,\ g=2,\ h=0,\ n\le93\). En efecto para cada n se sustituye \(p\le D+\lfloor(6(N+2)-61D)/10\rfloor\) en (8) y se recorre el intervalo permitido de los índices de altos y de d. Cuando el marco ajustado también es mínimo se puede proceder igual en él. Para \(n<37\), \(k=0\) por P16 y \(h=2\) en orden par se excluye por P20. Este cálculo no depende de P26 ni de la enumeración de capas de P24–P25 para \(g=0\).

## P28. Sin plazas externas en la frontera de P25

En cada uno de los tres valores \(n=63-4h,\ g=0\) los cuatro estados finales de P25 tienen \(z=9\) y un único x de grado tres en el exterior, con \(|S_x|=5\). Los cuatro son \((147,206),(147,214),(221,465),(221,481)\), dando el índice de capa del catálogo desde cero y la máscara de la única cubierta. En particular todo intercambio de x con un miembro de \(F-S_x\) produce un nuevo marco con un único exterior de grado tres. El vecino y de x de grado cuatro en X debe ver por tanto los cuatro vértices de \(F-S_x\). Agota así sus cuatro plazas hacia H. Para \(Q=\{x,y\}\) queda \(b=0\) en (6). 

Esto vale en ambos marcos de cada triángulo. Ahora \(L(j)\le6+\lfloor j/2\rfloor\) y el mismo límite vale para R en P25. Sumando con los dos índices de altos de suma a lo sumo ocho obtenemos \(a\le26-h\) y \(n\le55-2h<63-4h\). Por paridad queda \(n\le61-4h\) cuando \(g=0\).

## P29. Tres eliminaciones y testigos de grado ocho

Sea \(U\) un máximo de tamaño \(m-4+k=t_0-3\) y \(J=V-U\), de tamaño \(M=N+3\). En este nivel \(D=4k+2h-2\epsilon-4\), y en los casos \(g>0\) por encima de 36 vale −2 o −4 por P27. Tenemos \(M\le50\), y \(M\le49\) si \(D=-4,\ g>0\). Denotemos por P los vértices de grado cinco en J, por L los de grado seis con padre en P y por R los demás de grado seis. Escribamos \(p=|P|,\ l=|L|,\ a=|R|\). Llamamos B y Z a los conjuntos de grado siete y ocho, y empleamos \(r_w=d_P(w),\ d_w=d_L(w)\) en el recuento local.

Al retirar de J cualquier vértice de grado cinco, y luego otro que tenga ese grado en ese momento, quedan capas de grado cinco independientes, por P1, P16 y P21. Después del tercer paso toda arista baja debe pertenecer a un triángulo bajo. Estas reglas se aplican también cuando no se ha hecho ninguno de los pasos. Más precisamente la independencia se exige al inicio y tras uno y dos pasos, y la triangulación tras tres. Cada uno de L tiene exactamente un padre y L es independiente, pues se pueden retirar los padres de cualquier pareja. Cada miembro de B tiene a lo sumo dos padres y, si tiene dos, no ve hijos de ellos. En efecto basta retirar dos padres.

1. Un miembro v de R no ve dos hermanos de L, pues al retirar el padre y uno de los hermanos quedaría una arista baja entre v y el otro hermano. Si ve a dos hijos i,j de padres distintos x,y, existe un vecino de v en Z que ve a los cuatro \(x,y,i,j\). Tras retirar \(x,y,i\), v y j son bajos adyacentes. El tercer vértice del triángulo no puede ser de P, porque j perdió a su padre, ni de L porque L es independiente. Un miembro de R debería ver a i, pero tras quitar \(x,i\) sería bajo adyacente a v. Si fuera de B tendría que ver a dos de \(x,y,i\). No puede ver a x e y, ya que ve a j. Si ve a x e i, tras quitar \(x,i\) quedaría bajo adyacente a v. Si ve a y e i, lo mismo tras quitar \(y,j\). Por tanto es de Z y ve a los tres retirados.
2. Si v en B tiene dos padres x,y y ve a un hijo i de otro padre t, existe un vecino de v en Z que ve a \(x,y,t,i\). En efecto tras retirar \(x,y,t\) v e i son bajos adyacentes. Nuevamente no es posible un tercer vértice de P o de L o de R. En B debería ver a dos de los tres padres. No puede incluir a t, pues ve a i, pero si ve a x e y, ya era bajo adyacente a v tras esas dos retiradas.
3. Para \(w\in Z\) con \(r_w\ge4\), hay otro de Z que ve a w y a **todos** sus padres. Al retirar tres padres, cualquier arista de w hacia un cuarto se triangula con un vértice de Z, pues uno de B necesitaría tres padres y uno de L dos. Entre los a lo sumo cuatro vecinos que pueden proporcionar ese testigo, si ninguno ve a todos los padres, se puede escoger un padre omitido por cada uno y completar hasta cuatro, imposible. No hay siete padres. En ese caso w y su pareja tienen el mismo conjunto S de siete y están saturados. Ningún otro de Z ve cuatro de S, pues tendría una pareja distinta y esas dos parejas con tres padres comunes forman un core de orden siete. Al pasar S y la pareja al exterior, las 15 aristas entre los trasladados superan la suma de sus excesos sobre grado cinco, que es seis. Por P15 el resto ha de ser 3-degenerado. No puede iniciarse la eliminación, pues cada grado seis pierde a lo sumo uno, cada grado siete a lo sumo dos y cada grado ocho restante a lo sumo tres, sin pérdidas en los demás miembros de P. Ocho padres es imposible por la exigencia de pareja.

### Capacidad de los testigos

Contemos las \(5l\) incidencias de L distintas de las de sus padres. Los miembros de R cubren a lo sumo \(a+\sum_{v\in R}\binom{d_v}{2}\), pues \(d_v\le 1+\binom{d_v}{2}\). Los miembros de B con cero o un padre cubren a lo sumo siete o seis, respectivamente. Cada pareja de hijos en la suma de binomiales se asigna a un testigo de Z de la regla 1. Cada incidencia de un miembro de B con dos padres se asigna a un testigo de Z de la regla 2.

Para w de Z con \(r=r_w,\ d=d_w\), contemos sus d incidencias directas y las asignadas. Quedan a lo sumo \(8-r-d-\mathbf1_{r\ge4}\) vecinos utilizables para las asignaciones, por la regla 3. Para cada uno de R las parejas asignadas utilizan hijos distintos por padre dentro de su vecindario, de modo que aportan a lo sumo \(\binom{\min(r,d)}2\). Por cada vecino de B se asignan a lo sumo d y sólo si \(r\ge3\). Maximizando
\[
 d+(8-r-d-\mathbf1_{r\ge4})\max\left(\binom{\min(r,d)}2,\ d\,\mathbf1_{r\ge3}\right)
\]
en los d no negativos con factor no negativo, los valores \(C_r\) para \(r=0,\ldots,6\) son \(8,7,6,9,4,2,1\).

Se obtiene \(5l\le a+7b_0+6b_1+\sum_{w\in Z} C_{r_w}\), siendo \(b_i\) el número de miembros de B con i padres. Sustituyendo
\[
 a=M-p-l-|B|-|Z|,\quad l=5p-\sum_{w\in B\cup Z}r_w,\quad p=D+|B|+2|Z|
\]
resulta
\[
 M\ge31D+25b_0+20b_1+20b_2+\sum_{w\in Z}c_{r_w},
 \qquad(c_0,\ldots,c_6)=(55,50,45,36,35,31,26). \tag{9}
\]


### Consecuencia para la población

Escribimos \(z_i=|\{w\in Z:r_w=i\}|\). Por (9), \(13(p-D)\le M-31D\). Para \(D=-2\) da \(p\le6\), y para \(D=-4,\ g>0\) da \(p\le9\). En ese ámbito o cuando \(D=-2,\ g>0\) se tienen además las siguientes reglas.

* Si hay vértices con seis padres forman un solo grupo con el mismo conjunto S de seis, pues dos grupos distintos darían dos parejas disjuntas con al menos tres padres comunes por \(p\le9\). Por la regla 3 hay al menos dos en el grupo y no hay más de tres, pues cuatro con cuatro padres comunes ya dan un core. Las parejas de Z aquí y en lo que sigue consisten siempre en dos centros adyacentes.
* Tres centros de seis tampoco son posibles. Al menos dos de las tres aristas entre ellos existen, pues cada uno necesita compañero. Hacia el resto de J fuera de S y de los centros quedan a lo sumo dos incidencias. Ningún otro miembro de Z puede ver cuatro de S por el core de orden ocho. El resto de J ha de ser 3-degenerado, pues agregar S y los tres centros a U supera el límite de P15 al añadir al menos veinte aristas internas entre esos nueve vértices, cuya suma de excesos sobre grado cinco es sólo nueve. Un primer paso del resto consume las dos incidencias disponibles de los tres centros, porque los grados seis, siete y ocho pueden perder hacia S a lo sumo uno, dos y tres vecinos respectivamente y P es independiente. Los demás de P no ven a los centros. Un segundo paso es imposible, pues el primer paso sólo puede causar una pérdida más por vértice.
* Si hay dos de seis y \(p\le7\), cada otro de cuatro o más comparte al menos tres de S y necesita como compañero a uno de esos dos, de modo que sus padres están contenidos en S. Queda una sola plaza en cada centro de seis. Si hay uno de cinco, no puede haber otro de cuatro o más aparte de los dos centros de seis, pues producirían dos parejas disjuntas con tres padres comunes.

La sustitución entera de estas reglas en (9), usando \(20|B|\) en lugar de la contribución de B, da
\[
 p\le4\ (D=-2),\qquad p\le6\ (D=-4),\qquad g>0 .
\]
En el primer caso, \(p=4\) exige \(M\ge43\). El bucle populations en pruebas/profile29.py verifica las operaciones aritméticas y sólo usa condiciones necesarias.

### Una pérdida obligada

Sea ahora H un marco mínimo como en P25. Tomemos Q formado por tres vértices iniciales de una eliminación de X. Entonces \(U=X-Q\) es máximo por P21 y \(J=H+Q\) es de la forma anterior. Cada retirada en orden inverso de los tres miembros de Q aumenta en a lo sumo cuatro la población de grado cinco. Si en algún momento se rebaja un grado superior a seis, se pierde al menos una unidad.

Si no hay pérdida, todos los miembros de Q tienen grado cinco o seis inicialmente en J. También los tres miembros de un triángulo T de \(H_5\) deben tener grados cinco o seis en J. Ninguno de T puede tener grado cinco por la independencia de P y la de L. Si todos tienen grado seis, \(U+T\) tiene tamaño \(t_0\) y semicorte \(q-1\), luego es máximo. Es 3-degenerado, pues de contener un core el otro lado de tamaño \(c+1\) sería 3-degenerado con semicorte \(q-1<c+1+6+h\), contra P15. Aquí se usa que 2+ε−2k es positivo por P27. Por P16 su complemento tiene mínimo cinco. Por tanto ningún miembro de P toca a T y cada grado seis fuera de T lo toca a lo sumo una vez. Para los tres grados seis de T se necesitan en total tres incidencias con Q y Q incluye al menos un miembro de P. Esto es imposible.

Así \(|H_5|\le p+11\), lo cual da \(l_*\le p+8\) para el prefijo de P25. Añadiendo este límite a P27 para cada marco mínimo, pruebas/profile29.py da datos/profile29.log con \(n\le88\) en orden par, \(n\le78\) si además \(h=1\), y \(n\le83\) en orden impar con \(k=1\). La cuenta no requiere suponer que J tenga todos los padres posibles.

## P32. El marco de exceso uno

Escribimos \(J=H'\), \(Y=X'\) para un marco ajustado de P11 con \(g-u=1\). En particular \(J\) tiene tamaño \(c+2\), mínimo cinco, y contiene el triángulo de referencia en \(F=J_5\). Además \(|Y|=t_0-1,\ p(Y)=q-1\) e Y es 3-degenerado. Supondremos \(n\ge37\). Entonces
\[
 e(F)\le24.
\]
No se requiere que una arista pertenezca a la parte activa de P11 para aplicarle las reglas que siguen.

**Clasificación de las aristas.** Para \(ab\) en F el conjunto \(T=Y+a+b\) tiene tamaño \(t_0+1\), semicorte q y es 4-degenerado. Si T es 3-degenerado, es exacto y su complemento tiene mínimo cuatro. En efecto al eliminar un vértice de grado a lo sumo tres de T se obtiene un máximo exacto de tamaño \(t_0\) por P15–P16 y el complemento de ese máximo tiene mínimo cinco. La igualdad se usa en los tamaños \(m-1,m,m+1\) que correspondan.

Si ab no está en triángulo de F, \(J-a-b\) tiene mínimo cuatro, así que T es 3-degenerado. En cambio si ab está en un triángulo de F, \(J-a-b\) tiene un vértice de grado tres. Entonces T contiene un core y es por P3 un core óptimo entero. En particular \(J-a-b\) es 3-degenerado. Siempre que un vértice x de grado tres en Y vea sólo a dos de un triángulo L de F, todo vecino suyo z de grado cuatro en Y toca a L. Si no, eligiendo el par de L que contiene al omitido por x y a uno de sus vecinos, ambos x,z serían ajustados adyacentes en T. Por P5 z vería al tercero de L que es de grado exterior tres, contradicción. En el caso \(g=1\) la regla vale para todo grado cuatro en Y y todo triángulo, al ser T un core óptimo de tamaño c. No suponemos esa extensión para \(g=2\).

Como consecuencia, si \(y\in Y\) tiene grado propio a lo sumo tres, lo tiene al menos dos y ve por lo menos dos vértices de cada triángulo de F, o los tres si su grado es dos. Si ab no es triangular, algún vértice de \(Y\) debe tener grado tres en \(Y+a+b\) por la 3-degeneración de ese conjunto exacto. Los propios a,b tienen grado cuatro, luego el testigo es de grado tres en Y y omite ambos, o de grado dos y ve a uno solo.

Para un camino inducido \(a,b,d\) en F, \(Y+a+b+d\) es un core óptimo. Es 4-degenerado por retirada de los extremos y luego del centro. Tiene semicorte q, insuficiente para un 3-degenerado de ese tamaño por P15. Así cada vértice de grado tres en Y ve al menos uno del camino, y cada vértice de grado dos al menos dos.

**Si hay grado dos en Y**, sus a lo sumo seis vecinos en F cubren todas las aristas (también las no triangulares, pues \(Y+a+b\) tiene mínimo tres). Cada uno de esos seis tiene a lo sumo un vecino en F fuera de la cubierta, por la regla del camino. Sumando grados en la cubierta, \(2e(F)\le30+6\).

**Si sólo hay grados al menos tres en Y**, denotemos por W el conjunto de sus grados tres. Hay entre uno y cuatro por las nueve incidencias hacia Y del triángulo de referencia. Para \(x\in W\) escribimos \(S_x=N(x)\cap F\). Las aristas de \(F-S_x\) forman un emparejamiento \(M_x\), por las reglas del triángulo y del camino. Son aristas no triangulares en F y todas las no triangulares pertenecen a algún \(M_x\).

Para dos aristas distintas del mismo \(M_x\) de conjunto de extremos E, el conjunto
\[
 (Y-x)+E
\]
es un core óptimo. Tiene tamaño \(t_0+2\), es 4-degenerado y de valor q, luego se repite el argumento del camino. Sus cuatro extremos son ajustados, así que cualquier vértice de grado a lo sumo tres en el exterior tiene grado propio tres y ve a los cuatro por P5. Existe tal testigo, no es x (que conserva cinco incidencias en J), ni está en F porque no puede triangular una arista del emparejamiento.

Sea z de grado a lo sumo tres en \(Y-x\). Para \(k_x=|M_x|\ge2\) afirmamos que las incidencias de z con los extremos del emparejamiento y con los testigos de los pares suman al menos \(k_x\), sin duplicar incidencias. Si z tiene grado a lo sumo dos en \(Y-x\), debe ver dos o más extremos por cada par, que basta por suma. Si tiene grado tres debe ver al menos uno por cada par. Para ver menos de \(k_x\) en total debe omitir una arista y ver un extremo de cada una de las otras. En este caso es ajustado adyacente a un ajustado en el core de arriba para cualquier par que incluya la arista omitida. Por P5 ve también al testigo del par.

Se deduce \(k_x\le4\). En efecto z tiene en J a lo sumo cuatro vecinos si es de grado cuatro en Y, y si es de grado tres tiene cinco pero al menos uno de ellos está en el triángulo de referencia y fuera de los extremos y de los testigos. Esto último se sigue de que ve dos o más de ese triángulo y x sólo puede omitir uno.

**Recuento de aristas.** Si \(W=\{x\}\), al quitar \(M_x\) todas las aristas restantes están en triángulos y son cubiertas por \(S_x\). Hay a lo sumo 21 de ellas por el primer recuento de P12 (que sólo utiliza grado máximo cinco, cubierta de tamaño a lo sumo cinco y aristas trianguladas). Basta tratar \(k_x=4\). En ese caso z tiene grado cuatro en Y y es vecino de x. Si z no toca a \(S_x\), cada triángulo debe estar en \(S_x\) o tener su único vértice fuera de \(S_x\) entre los vecinos de z, por la regla de los vecinos de x. Precisamente la cuenta de cuatro incidencias agota los vecinos de z en J con los extremos y los testigos, todos fuera de \(S_x\). Por tanto la unión T de los triángulos tiene tamaño a lo sumo nueve. El resto de J tras retirar T es 3-degenerado, pues T contiene un triángulo. Como \(p(J)=q-1\), \(e(J)=3|J|-3-s+1\) en el marco de exceso uno. Restar las aristas que tocan T da
\[
 e(T)\le2|T|-3+s-1\le16 ,
\]
usando \(s=g+h\le2\). Esto es suficiente.

Sea ahora \(|W|\ge2\). Si algún \(x\in W\) tiene \(|S_x|\le4\), \(e(F)\le5|S_x|+k_x\le24\). Podemos suponer que todos tienen cinco vecinos en F. Cada vértice de \(S_x\) está en a lo sumo tres aristas no triangulares, pues cada una necesita un emparejamiento distinto entre los de \(W-x\). Si \(S_x\) tiene i aislados internos, éstos no están en triángulos y pierden al menos dos plazas cada uno. Así
\[
 e(F)\le25-2i-\lceil(5-i)/2\rceil+k_x.
\]
Supongamos \(e(F)\ge25\). Entonces \(i=0\) para todo x, o bien \(i=1,\ k_x=4\) con igualdad en la cuenta. Se analiza a continuación el coste de esos casos.

En ambos casos \(k_x\ge3\) y al menos cuatro miembros de \(S_x\) están en triángulos. Si \(i=0\) se ha perdido a lo sumo una plaza por los grados, y si \(i=1\) todos los demás tienen grado cinco. En particular hay al menos cuatro de grado no menor que cuatro y ello exige algún triángulo por el límite de tres aristas no triangulares por vértice.

Para \(x,z\in W\) distintos se aplica a z la cuenta de los pares de \(M_x\). Como sus cinco incidencias exteriores llegan a F, no ve testigos de pares y ha de ver al menos \(k_x\) extremos. Por tanto
\[
 1\le |I|=|S_x\cap S_z|\le5-k_x\le2 .
\]
Todo triángulo contiene a un miembro de I porque reúne al menos dos vecinos de x y dos de z. Si hubiese uno solo en I, la unión de todos los triángulos tendría a lo sumo seis vértices, cuando contiene al menos \(4+4-1=7\). Luego \(|I|=2\) y \(k_x=k_z=3\).

Queda la igualdad en el recuento para los dos, con \(i=0\). Sus cinco vecinos tienen grado cinco en F, y cada una de las dos cubiertas induce exactamente tres aristas. Pongamos \(A_0=S_x-I,\ B_0=S_z-I\), ambos de orden tres. Cada miembro de \(A_0\) está en un triángulo y ve a I. Por tanto las tres aristas de \(S_x\) van de \(A_0\) a I y cada miembro de I ve al menos uno de \(A_0\). Lo mismo vale en \(B_0\). Cada miembro de \(A_0\) tiene un solo vecino en I y a lo sumo uno fuera de \(S_z\) por el emparejamiento \(M_z\), así que ve a los tres de \(B_0\). Ahora \(S_x+S_z+x+z\) contiene un core de diez vértices. Cada vértice de \(A_0,B_0\) tiene al menos cuatro vecinos ya en la unión de las cubiertas y cada uno de I ve a ambas diferencias y a x,z. Esto contradice la cota de masa y demuestra P32.


**Aplicación al cruce.** En el recuento de P12 con \(g-u=1\), el número v de bajos efectivos del segundo prefijo satisface ahora \(2v+3+d\le3j+24\), donde d contabiliza las incidencias perdidas por los desplazamientos. Se añade esta condición a P29 en `pruebas/profile32.py` con registro `datos/profile32.log`. Para \(g=1\) resulta \(n\le82\) si \(h=0\) y \(n\le72\) si \(h=1\). Para \(g=2\) no mejora el máximo \(n\le83\), aunque si \(u=1\) se requiere \(n\le73\). Junto con P10 y P28 se deja pendiente únicamente \(27\le n\le83\).

## P36. Alternativa global de los aislados

Llamamos aquí máximo a un conjunto de tamaño \(t_0\) que alcanza \(f(t_0)\) y es 3-degenerado. En el rango pendiente todo conjunto de ese tamaño que alcanza el máximo es 3-degenerado. Para \(k=0\) lo dice P1 y para \(k=1\) su complemento tendría tamaño \(m+1\) y semicorte \(q_0\) si el conjunto contuviera un core, imposible para un 3-degenerado por P15. No requerimos que el complemento H de un máximo tenga una arista baja.

Sea \(D=4k+2h-2\epsilon\) como en P27. Se verifica la siguiente alternativa para todo el grafo.

1. Si \(D=2\), existe un máximo con algún vértice aislado en \(H_5\).
2. Si \(D=0\) y **ningún** máximo tiene aislados en \(H_5\), cada H tiene ocho o nueve vértices de grado cinco y ningún grado ocho. Hay a lo sumo dos vértices de grado tres en el exterior X de H. Cada uno ve a cuatro o cinco de los bajos de H. Si hay dos, \(|H_5|=8\) y sus cubiertas tienen cinco elementos cada una, dos comunes y unión \(H_5\).

### Dos eliminaciones antes del máximo

Suponemos que no hay aislados en ninguno de los máximos. Tomemos un conjunto máximo en número de aristas U de tamaño \(t_0-2\). En \(J=V-U\) usamos los conjuntos P de grado cinco, B de grado siete, Z de grado ocho, de tamaños \(p,b,z\) respectivamente. Se tiene \(p=D+b+2z\). Por P16 y P23, P es independiente y los vecinos de P de grado seis son hijos de un único padre de P. Sea \(L_i\) la familia de hijos de i y \(l=\sum |L_i|\). Es independiente cada \(L_i\). Pongamos \(r_w=d_P(w)\). Para \(w\in B\) vale \(r_w\le5\). Si \(r_w\ge3\), w tiene al menos un compañero vecino en B que ve a tres padres suyos, y para \(r_w\ge4\) uno de ellos ve a todos sus padres. Por conteo
\[
 l=5p-\sum_{w\in B\cup Z} r_w\ge5D+2z.
\]

Si \(p\ge2\), borramos dos padres distintos i,j, lo que deja el complemento de un máximo por P16. Su capa de grado cinco es exactamente
\[
 (P-\{i,j\})\ \cup\ L_i\ \cup\ L_j\ \cup\ B_{ij},\qquad
 B_{ij}=\{w\in B:w\sim i,\ w\sim j\}.
\]
Cada uno de sus vértices está en algún triángulo por ausencia de aislados y P16. En particular todo hijo de i tiene un vecino en \(B_{ij}\), pues fuera de ese conjunto en la capa sólo ve a miembros del independiente \(L_j\). Además para cada terna de padres hay dos vértices adyacentes de B que ven a toda la terna, usando el triángulo del tercer padre tras borrar los otros dos. Para cada hijo y cada otro padre se necesita un contacto con un miembro de B. El aporte de w es a lo sumo
\[
 a(r_w),\qquad (a(0),\ldots,a(5))=(0,0,5,6,6,4).
\]
Cada contacto con un hijo cuyo padre ve w aporta como máximo \(r_w-1\) opciones y para \(r_w\ge3\) se reserva una plaza al compañero de B. Así
\[
 (p-1)l\le6b,\qquad 2\binom p3\le\sum_{w\in B}\binom{r_w}3\le10b. \tag{11}
\]
Para \(D=2\) serían \(p\ge2,\ l\ge10,\ b\le p-2\), imposible. Esto prueba el primer punto.

### Clasificación cuando D es cero y hay dos o más padres

Si \(D=0\), \(b\le p\) y (11) da \(p\le7\). Para \(p\le5\) no hay vértices en Z en el caso \(p\ge2\). En efecto si \(z\ge1\), \(l\ge5p-p(b+z)=p(5-p+z)\). En \(p=2,3,4,5\) esto da \(l\ge8,9,8,5\) respectivamente, contra \((p-1)l\le6(p-2z)\).

Dos parejas disjuntas de centros adyacentes de B no pueden tener tres padres comunes, pues formarían un core de siete vértices con ellos. Para \(5\le p\le7\), si hay miembros de B con cinco padres tienen todos el mismo conjunto de padres y son dos o tres. En efecto cada uno necesita compañero con los mismos cinco. Dos grupos distintos tendrían al menos tres padres comunes entre sus dos conjuntos de cinco y darían las parejas prohibidas. Cuatro centros del mismo grupo dan un core con cuatro de sus padres. Para \(p=7\) la segunda desigualdad de (11) exigiría siete centros de cinco padres. Para \(p=6\) exige al menos tres de cinco porque \(2\cdot10+4\cdot4<40\). Pero las diez ternas que incluyen al sexto padre requieren al menos veinte incidencias, y los tres o menos centros restantes aportan a lo sumo tres cada uno a esas ternas.

Para \(p=4,5\), cada hijo tiene que ver al menos dos centros de B. Si v sólo ve a uno, éste ha de ver a todos los padres por los pares que contienen al padre de v. En el triángulo de v tras cada par, el otro vecino tiene que ser un hijo del otro padre que también vea al centro. Por tanto el centro vería al menos p hijos y p padres, imposible. Con \(z=0\), \(b=p\) y las plazas de B,
\[
 2l+2e(B)\le 7p-\sum_B r_w=2p+l,\qquad l+2e(B)\le2p.
\]
En \(p=4\), \(l\ge4\). Con una sola arista en B sus dos extremos deben ver a los cuatro padres y los otros centros a lo sumo a dos cada uno. Entonces \(l\ge8\), imposible. Con al menos dos aristas se requiere \(l=4\), que daría un \(K_{4,4}\). Para \(p=5\) si no hay centro de cinco, se necesitan al menos tres aristas de B para cubrir las diez ternas, y \(l\ge5\), imposible.

En \(p=5\) con algún centro de cinco, llamemos grandes a los centros con al menos tres padres, de número a. Cada grande fuera del grupo de cinco padres tiene que ver a algún centro del grupo por la prohibición de dos parejas disjuntas con tres padres comunes. Con dos centros en el grupo queda en cada uno una sola plaza, luego \(a\le4\). Con tres en el grupo no hay más grandes, pues un cuarto grande unido al grupo daría un core con éste y tres padres del cuarto. En ambos casos hay al menos \(a-1\) aristas entre los grandes. Cada hijo debe ver a alguno, pues quedan a lo sumo tres centros con hasta dos padres y han de cubrirse los otros cuatro padres. Así
\[
 15+2a\le l+\sum_{w\text{ grande}}r_w\le7a-2(a-1),
\]
imposible para \(a\le4\).

Para \(p=3\) deben existir al menos dos grandes que vean a los tres, adyacentes por la terna. Si el tercero no es grande, cada hijo ha de ver a uno de esos dos y hay al menos siete hijos para seis plazas. Si lo es, hay seis hijos y los tres grandes tienen cada uno un compañero, por lo que ofrecen a lo sumo ocho plazas para los hijos. Al menos cuatro hijos ven a un solo centro cada uno. Todo centro que vea a un hijo de éstos necesita tres plazas para hijos de tres padres distintos, por el argumento del triángulo anterior. A lo sumo dos de los centros tienen esas tres plazas, ya que el tercero debe tener dos vecinos en B. Algún centro tiene dos de tales hijos. Los tres hijos que ve forman un triángulo, porque cada uno de los dos hijos de contacto único debe ver a los dos hijos de los otros padres que ven al mismo centro. Esos tres hijos, los tres centros y los tres padres dan un core de orden nueve, prohibido.

Para \(p=2\) necesariamente los dos centros ven ambos padres. En otro caso al menos siete hijos requerirían un contacto con el único posible centro común, que sólo tendría cinco plazas. Queda la configuración de dos centros comunes y tres hijos de cada padre.

### Regreso a los máximos

Todo máximo de orden \(t_0-1\) se obtiene de un U como arriba añadiendo un padre, por P1 y P21. Cuando \(p=1\) se tiene \(b=1,\ z=0\), y al eliminarlo quedan cuatro o cinco bajos. Para \(p=2\), única alternativa si hay un padre, quedan cuatro bajos. En cada máximo X de tamaño \(t_0\), al quitar un \(x\in X_3\) se vuelve a ese nivel. El número de bajos allí es \(1+|H_5|-d_{H_5}(x)\). Así \(8\le |H_5|\le9\), usando P16 y \(D=0\), y se deduce el límite anunciado para los contactos de x y la ausencia de grados ocho en H. Si hay dos vértices en \(X_3\), se pueden quitar conjuntamente por P21. En J son padres, luego por el caso \(p=2\) el conjunto bajo en H son los dos centros y los dos tríos de hijos, y los contactos de cada uno son sus hijos y los centros. Un tercer miembro de \(X_3\) necesitaría omitir a otros tres miembros de \(H_5\) disjuntos de los ya omitidos por ambos. Eso es imposible con ocho.

## P37. Exclusión de cuatro hijos en el caso sin grados altos

Sea \(D=2\) en P36, U un máximo de tamaño \(t_0-2\). Supongamos que en \(J=V-U\) no hay grados siete ni ocho. Entonces \(J\) consta de dos padres P de grado cinco, sus diez hijos L de grado seis y el resto R de grado seis. **Ningún miembro de R ve cuatro hijos.** En particular
\[
 |R|\ge17,\qquad N\ge27 .
\]

En efecto P y L por separado son independientes y cada hijo tiene un solo padre por P16 y la regla de los testigos de grado siete de P27. Cada hijo tiene cinco vecinos en R. Si w de R ve dos hijos, tiene en R un vecino que también ve a los dos. Basta retirar ambos padres y luego el primero de los hijos. Tras retirar los padres se tiene un máximo en \(t_0\) con todos los hijos aislados dentro de la capa baja. Tras la retirada del primer hijo, P19 exige un triángulo de la nueva capa en la arista del otro hijo con w. Si w tiene cuatro o más hijos, quedan a lo sumo dos vecinos en R y uno ve a todos esos hijos, pues dos subconjuntos propios no pueden cubrir todos los pares.

Usaremos que todo conjunto de hasta doce vértices es 3-degenerado. Aquí \(10\cdot5\le6|R|\) da \(N\ge19\) y \(n=2N-3+g\ge35\), suficiente por masa. Supongamos que r y s son adyacentes en R con un conjunto S de **cuatro** hijos comunes. Si hay un quinto basta elegir cuatro de ellos. Tienen a lo sumo un vecino común en R.

### Las dos alternativas de un triángulo

Para cualquier triángulo T de vértices de grado seis en J, \(p(U+T)=q\), pues \(p(U)=q-3\) y se suman tres. Es 4-degenerado quitando primero los vértices del triángulo. Si \(J-T\) tiene mínimo cuatro, \(U+T\) es 3-degenerado. Si \(J-T\) tiene algún grado a lo sumo tres, entonces \(U+T\) es un core entero. En efecto, si fuese 3-degenerado, al ser de orden \(t_0+1\) y valor q sería exacto. Quitando un vértice de grado a lo sumo tres se llega a un máximo de orden \(t_0\) por P1 y P16. Su complemento tendría mínimo cinco por P16, imposible porque añadir un vértice no remedia un grado tres. Así \(U+T\) contiene un core, su complemento es 3-degenerado y P3 da la afirmación.

Sea \(S_1\) la parte de S cuyos miembros a tienen un vecino común con r y s en J. Este vecino ha de estar en R, por la independencia de L y las vecindades de los padres. Si \(S_1\ne\varnothing\) denotamos por t el único posible. Pongamos \(S_0=S-S_1\). Para cada \(a\in S_0\), \(J-\{a,r,s\}\) tiene mínimo cuatro. En la eliminación de \(U+\{a,r,s\}\) el primer vértice \(y_a\) de grado a lo sumo tres pertenece a \(U_3\) y omite a los tres, pues éstos tienen grado cuatro y U tiene mínimo tres por P21. Por tanto
\[
 H_a=J-\{a,r,s\}+y_a
\]
tiene mínimo cinco. Así \(y_a\) tiene que ver al padre de a y a los otros tres hijos de S, pues quedaron de grado cuatro. En particular los \(y_a\) son distintos.

Si existe t, también debe verlo cada \(y_a\), por el mismo motivo. Se agotan sus cinco vecinos en J. En \(H_a\) son bajos \(y_a\) y cada \(b\in S_0-\{a\}\). La arista \(y_ab\) necesita un tercer bajo común por P16. Entre los vecinos de \(y_a\) sólo cabe el padre de a, porque b no ve a t ni a otros hijos. Por tanto si hay t todos los hijos de \(S_0\) tienen un mismo padre cuando son al menos dos.

### Contradicciones

* Si \(|S_1|=0\), tomemos r,s y los cuatro hijos S. Si éstos se reparten dos y dos entre los padres añadamos ambos padres y los cuatro \(y_a\). En otro caso añadamos un padre con al menos tres hijos en S y los \(y_a\) de esos hijos. Cada padre incluido ve a sus hijos y sus testigos, cada testigo ve al padre y a tres hijos y cada hijo ve a r,s y al menos dos testigos. Es un core de a lo sumo doce vértices.
* Si \(|S_1|=1\), sirven r,s,t, los cuatro hijos y los tres \(y_a\). Cada testigo ve a t y a tres hijos, t ve a r,s y a los testigos. Todos los hijos ven a r,s y a dos testigos o más.
* Si \(|S_1|=2\), tomemos r,s,t, los cuatro hijos, los dos \(y_a\) y el padre común de los dos hijos de \(S_0\). Este padre ve a ambos hijos y a ambos testigos. Los hijos de \(S_0\) ven a r,s, al padre y al testigo del otro. El resto tiene grado al menos cuatro.
* Si \(|S_1|=3\), tomemos r,s,t, el único \(y_a\) y los tres hijos de \(S_1\). Hay todas las aristas entre los cuatro primeros y los tres últimos y ningún aislado entre los cuatro primeros.
* Si \(|S_1|=4\), \(T=\{r,s,t\}\) es un triángulo completo a S y sin más vecinos en J. Por la alternativa anterior \(U+T\) es un core, pues S queda de grado tres. Si algún \(w\in R-T\) ve a tres de S debe haber un vecino suyo en R que ve a los mismos tres. En efecto cada par exige un compañero y a cada hijo le queda un único vecino de R fuera de \(T+w\). Con w, su compañero, T y esos tres hijos resulta un core de ocho vértices. Si ningún w ve a tres de S, el conjunto \((L-S)+(R-T)\) tiene mínimo cuatro. Los hijos conservan cinco vecinos en R y cada miembro de \(R-T\) pierde a lo sumo dos vecinos. Es disjunto del core \(U+T\).

Todos los casos son imposibles. Así \(50\le3|R|\), lo cual prueba las cotas pues \(N=|R|+10\).

## P38. En D igual a dos son indispensables los grados altos

En la situación de P37, **no existe tal máximo U**. Para \(D=2\), en todo máximo de tamaño \(t_0-2\) el complemento J tiene al menos un vértice de grado siete u ocho.

### Un límite superior de tamaño por un marco elegido

Conservamos P,L,R de P37 y denotamos por \(r=|R|\). Por P16 y los límites ya probados, \(r=N-10<50\). Dos hijos comparten algún vecino en R. Por P37, hay dos vértices adyacentes de R que ven a un mismo hijo x. Retiremos de J al padre y luego a x, obteniendo un marco mínimo H de P16. Su capa baja incluye esa arista y consta del otro padre, de los cuatro hermanos de x y de los cinco vecinos de x en R. No hay grados altos distintos de seis.

En el cruce P11 con cualquier triángulo bajo de H escribamos \(l,i\) para los números de bajos y altos del primer prefijo, \(v,j\) para los del prefijo en el ala ajustada y d para el número trasladado del segundo prefijo. Así \(l\le7\), \(a=N-3=r+7\) y \(g+h=2\). Por las cuentas de P11 y P16,
\[
 i+j\le8-h,\qquad
 a\le10+l+v+d-g-h-\max(0,v+j+d-l-i-2-g).
\]
En detalle \(\lambda_P\le l,\ \lambda_Q\le v+d\), y al poner \(t=l+i+v+j+d\) se tienen \(p(Z)\ge9+t+h\), \(p(Z)\ge q\), \(p(W)\ge q+\max(0,v+j+d-l-i-2-g)\). La suma es a lo sumo \(q-1+18+l+v+d\). Si \(j\ge1\),
\[
 a\le12+2l+i-j-h\le20+2l-2j-2h\le32.
\]
Si \(j=0\), \(2v+3+d\le v+3+14\) por el exceso de la capa baja en P11, contando las aristas del triángulo y los dos anteriores necesarios por cada bajo, con déficit al menos d en el orden restringido. Así \(a\le29\). Concluimos \(r\le25\).

### Contactos de un vértice del exterior

Fijemos \(y\in U_3\) y marquemos sus cinco vecinos en J. Denotemos por \(\alpha,\beta,\gamma\) los números de marcas en L,R,P, respectivamente. Existen tales y por P21. Una configuración de dos hijos y dos vecinos comunes adyacentes de R debe tener una marca. De hecho con esos cuatro vértices S se tiene \(p(U+S)=q\) y tamaño \(t_0+2\), por lo que contiene un core por P15. Es 4-degenerado quitando primero los hijos, así que P3 lo hace un core entero. Además todo \(K_4\) entre vértices de grado seis en J lleva al menos dos marcas, aplicando la alternativa de P37 a cada una de sus caras.

Sea \(d(w)\) el número de hijos **sin marca** que ve \(w\in R\), a lo sumo tres por P37. Si \(w\) no está marcado y \(d(w)\ge2\), cada par de estos hijos exige un vecino marcado de w en R que vea a ambos, por P37 y la propiedad de las cuatro puntas anterior.

Distribuyamos el exceso \((d(w)-1)_+\) de cada w sin marca entre sus vecinos marcados de R. Si tiene dos hijos omitidos basta asignar la unidad a un testigo del par. Si tiene tres y hay un testigo de los tres, se pueden dar ambas unidades a ese testigo. En otro caso los tres pares tienen testigos distintos y se les puede dar \(2/3\) a cada uno.

Cada marcado \(z\in R\) absorbe a lo sumo siete unidades contando su exceso propio. Si \(d(z)\le1\) no recibe nada. Si \(d(z)=2\) recibe a lo sumo cuatro además de la suya. Si \(d(z)=3\) recibe de tres vecinos a lo sumo, y no puede recibir dos unidades de cada uno de tres, pues z con esos tres y los tres hijos formaría un core de orden siete. Por tanto
\[
 50-5\alpha=\sum_{R}d(w)\le r+7\beta,\qquad
 r\ge15+2\alpha+7\gamma. \tag{12}
\]
Así, si r y s (usados aquí como vértices) son adyacentes en R con tres hijos comunes, **cada uno de ellos tiene un vecino común con ambos en R**. Si para algún hijo faltara tal vecino, el \(y_a\) de la prueba de P37, que funciona igual con sólo tres hijos, daría \(\alpha\ge2,\ \gamma\ge1\), y (12) exigiría \(|R|\ge26\).

### Dos mejoras de la distribución

Siempre que un w no marcado de exceso dos tenga un vecino z marcado que ve a sus tres hijos sin marca, existe, para cada hijo, un tercer miembro de R vecino de z, w y del hijo. Éste debe estar marcado por la regla del \(K_4\). Por tanto, si hay dos o más testigos marcados de los tres hijos se reparte el exceso entre dos de ellos. Si hay uno solo, al menos otros dos vecinos marcados de w se reparten los tres hijos como terceros miembros. Como w tiene a lo sumo tres vecinos en R, alguno de estos otros dos ve dos de los tres hijos. Puede repartirse una unidad a éste y otra a z. Conservando las demás reglas, cada marcado recibe a lo sumo una unidad por vecino, sólo cuando ve al menos dos hijos omitidos. Así su contribución con exceso propio es a lo sumo \(d-1+6-d=5\). Esto da
\[
 r\ge 50-5\alpha-5\beta=25+5\gamma .
\]
Por tanto \(r=25\) y **ningún** \(y\in U_3\) ve a un padre.

Ahora para *cualquier* par de vértices adyacentes de R con al menos dos hijos comunes, cada uno de esos hijos tiene un vecino común con ambos en R. En caso contrario se obtiene \(y_a\) que ve a su padre. Para todo w sin marca de exceso positivo, elijamos un par de sus hijos no marcados y el testigo z marcado de ese par. Para uno de los hijos hay también un tercer miembro en R que ve a w, z y al hijo. Está marcado por el \(K_4\). El exceso de w, a lo sumo dos, se puede distribuir entre z y ese tercero, a lo sumo una unidad a cada uno. Todo receptor ve un hijo sin marca y al menos un vecino marcado en R, de modo que como máximo aporta \(d-1+6-d-1=4\), contando su propio exceso. Entonces \(r\ge25+\beta\) y todas las marcas están en L. Pero existe una pareja de hijos con testigos adyacentes y acabamos de demostrar que produce un \(K_4\) con tres vértices de R y un solo hijo. No puede tener dos marcas. Contradicción.

## P39. Un vértice de grado siete tampoco basta

Con U y J como en P38 y \(D=2\), se tiene
\[
 |J_5|\ge4 .
\]
En particular si hay sólo tres vértices de grado cinco, el caso es imposible. Expondremos primero un recuento válido incluso con más centros. Usamos P para los padres de grado cinco, L para sus vecinos de grado seis, R para los restantes de grado seis y llamamos centros a los de grado siete u ocho en J. Sea \(r=|R|\).

### Hijos sin vecinos entre los centros

Denotemos por M el conjunto de hijos sin vecinos entre los centros. Por P27 no ven otros hijos y tienen cinco vecinos en R. Si dos de ellos comparten un vecino de R, éste tiene un compañero adyacente en R que los ve a ambos. Se retiran sus padres (uno o dos distintos) y a continuación uno de los hijos, como en P37. Los dos hijos son aislados en la capa baja tras quitar los padres porque no tocan centros ni hijos, y en el caso de un solo padre la independencia se sabe por P16. El tercer bajo del triángulo requerido por P16 o P19 sólo puede ser miembro de R y haber perdido como vecino al hijo retirado.

Siempre que dos vértices u,v adyacentes de R tengan cuatro hijos comunes en M, la única posibilidad de P37 es que formen con un tercero de R un triángulo completo a los cuatro, sin más vecinos en J. Para comprobar la extensión, llamemos S a estos cuatro hijos. Los argumentos de P37 hasta el último caso sólo usan lo siguiente.

* Para \(a\in S\) sin tercer vecino común con u y v, \(J-\{a,u,v\}\) tiene mínimo cuatro. Los centros pierden a lo sumo tres, los padres a lo sumo uno, los posibles vecinos comunes sólo están en R. El testigo \(y_a\) y sus contactos se obtienen igual. En presencia de un tercero común a u,v y a parte de S, los casos de uno, dos o tres de S se contradicen por los mismos cores de P37.
* Si ninguno de S tiene ese tercero y dos miembros a,b son hermanos, bastan \(u,v,S,y_a,y_b\) y su padre. Cada hijo no incluido en la pareja ve a ambos testigos y los de la pareja ven al padre y al testigo del otro. El resto también tiene grado cuatro o más.
* Si los cuatro padres son distintos, en \(H_a=J-\{a,u,v\}+y_a\) hay una arista baja del testigo al padre de a. Para triangularla debe haber un quinto vecino del testigo en J, bajo en \(H_a\), que ve al padre. No es otro padre y no es centro, pues debería perder al menos tres aristas y no ve a a. Debe ser un hijo del mismo padre que a, y como no ve a a necesita ver a u y v. Para los cuatro padres harían falta cuatro de estos vecinos extra, pero u sólo tiene una plaza disponible.

Los grupos de tres vértices de R completos a cuatro hijos son disjuntos en R porque consumen todo el grado de cada miembro. Cada miembro de R con cuatro o más hijos en M pertenece a uno de esos grupos, por la cobertura de pares con a lo sumo dos vecinos. El límite de masa usado en las exclusiones pequeñas vale aquí cuando \(n\ge27\), pues los cores anteriores y los de los casos con tercero de P37 tienen a lo sumo diez vértices.

Fijemos de nuevo \(y\in U_3\) y marquemos sus vecinos de J. Sean \(\alpha,\beta\) las cantidades de marcas en M y R. Cada grupo de tres exige **dos marcas en R**. De lo contrario el requisito de dos marcas en cada \(K_4\) de P38 exigiría marcar los cuatro hijos, y éstos con el grupo y el propio y darían un core. Las reglas de P38 sobre diamantes y \(K_4\) entre grados seis siguen siendo aplicables, pues sólo requieren la alternativa del triángulo y los grados de los cuatro vértices en J.

Repetimos la primera distribución de P38 contando los hijos no marcados en M. Cada grupo de tres contribuye al exceso a lo sumo nueve en total, cubierto con margen por sus dos marcas. Fuera de esos grupos se puede aplicar exactamente la cota siete de P38. En particular
\[
 r\ge 5|M|-5\alpha-7\beta. \tag{13}
\]
Si para todo y se cumple \(\alpha+\beta\le b\) y \(r<5|M|-7b+4\), podemos reemplazar el siete de (13) por cinco. En efecto dos miembros adyacentes de R con tres hijos comunes no marcados de M necesitan tercer vecino común para cada uno de esos hijos. Si faltase, el testigo \(y_a\) correspondiente marca dos hijos de M, contradiciendo (13) para ese testigo. Esto permite la segunda distribución de P38 y los grupos de tres aún quedan cubiertos por sus dos marcas.

### Aplicación con un solo centro de grado siete

Si \(|P|=3\), hay exactamente un centro w de grado siete por \(D=2\). Tiene \(s\le2\) padres por P23. Escribamos \(d=d_L(w)\), así \(|L|=15-s\), \(d\le7-s\), \(r=N+2-4-|L|\).

**Caso de hijos adyacentes.** Si hay una arista ab entre hijos, se tiene \(s=2\) y w ve a a,b y a sus dos padres i,j por P27. Al retirar i,j la capa baja de H consta del padre restante, los dos grupos de cuatro hijos y w. La arista ab es activa. El cálculo de P38 con diez bajos da \(N\le35\), luego \(r\le20\). Además \(|M|=13-d\ge8\). El conjunto \(U+\{i,a,b,j\}\) es un core óptimo entero. En los cuatro añadidos el grafo es el camino en ese orden, con aristas a U en cantidades \(3,2,2,3\), por lo que todos son ajustados, hay 4-degeneración y el valor es q. Se aplica P15 y P3 como en P38. Cada y de \(U_3\) ve al menos uno del camino, y si sólo ve a uno, él mismo es ajustado adyacente a otro ajustado. Entonces tiene que ver a w por P5, pues w tiene grado tres en el exterior. Se consumen dos marcas fuera de M y R, así que \(\alpha+\beta\le3\). Como \(20<40-21+4\), se puede usar el cinco en (13), dando \(r\ge25\), imposible.

**Caso de L independiente.** En este caso usamos todos los hijos. Si \(s=2\), w no ve a ningún hijo de sus dos padres. Al retirar a ambos, toda arista de w a uno de sus hijos en la capa baja carecería de triángulo. Dos hijos cualesquiera con un vecino común en R requieren un compañero en R, salvo que \(s=1\) y el propio w pueda servir de compañero. En efecto quitando sus padres y luego uno de los hijos, el tercero de la triangulación ha de ser de R o w. Si \(s=0\) w no baja a grado cinco. Si \(s=2\), para ser el tercero tendría que ver al menos al hijo que queda, de padre distinto de los dos de w. El otro hijo tendría que tener el mismo padre, o ser vecino de w si sólo se retiró a un padre de w. En ambos casos w no pierde las dos incidencias necesarias. Para \(s=1\) un compañero w ve a los dos hijos y al menos uno de ellos tiene por padre al vecino de w en P.

Hay un par de hijos con vecino común en R ya que \(5|L|-d>r\) por \(N\le42\). Si el compañero es de R basta quitar un padre y el hijo correspondiente para activar una arista baja. Si es w, se usa un hijo de su padre. La capa baja tiene a lo sumo once vértices por las dos retiradas. El cálculo del cruce de P38 con \(l\le8\) da \(a\le34\) y \(N\le37\), así \(r\le22\).

Las exclusiones de cuatro hijos comunes de dos miembros adyacentes de R valen con L entero en lugar de M. Basta que L sea independiente para los casos con hermanos y con un tercero, y sólo hay tres padres. Cuando \(s=0,2\) todo compañero es de R y (13) se lee
\[
 r\ge5|L|-d-5\alpha-7\beta\ge65-5-35=25
\]
para \(s=2\), y al menos \(75-7-35\) para \(s=0\). Aquí \(\alpha\) cuenta las marcas en L, y se ha descontado d al contar las incidencias de los no marcados hacia R.

Para \(s=1\) se permite w como receptor adicional no sujeto a marcas. Un vértice de R con cuatro o más hijos fuera de los grupos de tres tiene a w como compañero que ve a todos sus hijos, pues sólo dispone de dos plazas para cubrir todos los pares y no hay compañero en R que los cubra todos. Si no está marcado asignamos todo su exceso a w. En el resto, se usa la primera distribución de P38 con w como opción además de los marcados de R. La asignación a w desde cada vecino de R es a lo sumo \((d-1)_+\). Si sólo ve dos de los hijos, como máximo se le asigna una unidad (o \(2/3\) en un reparto entre tres). Los receptores marcados de R con cuatro o más hijos fuera de los grupos reciben como máximo dos unidades además de su propio exceso, pues están junto a w y disponen a lo sumo de una plaza más. Su exceso propio no supera cuatro. Por tanto
\[
 r\ge70-d-35-(6-d)(d-1)_+\ge25.
\]
En todos los casos se contradice \(r\le22\). P38 y este resultado dejan \(|P|\ge4\).

## P40. Exclusión de D igual a dos

Se excluye **toda la familia \(D=2\)**. Usamos P39 y conservamos los conjuntos P,L,R y M de esa sección para el complemento J de cualquier máximo U de tamaño \(t_0-2\). Sean B los centros de grado siete y Z los de grado ocho. Escribamos
\[
 p=|P|,\quad l=|L|,\quad r=|R|,\quad z=|Z|,\quad
 p=2+|B|+2z,\qquad r=N+4-2p+z-l .
\]
Por P39 se tiene \(p\ge4\). Tenemos \(N\le42\) por P28, P29 y P32. Para \(y\in U_3\) marcamos sus cinco vecinos en J como en P39.

### Retroceso de un paso y exclusión de los centros de grado ocho

En \(J+y\) los padres son y y los padres no marcados de J. Su número \(p'\) es a lo sumo cuatro por P29, pues en ese nivel el parámetro es −2 y el tamaño es \(N+3\le45\). Esta aplicación incluye \(g=0\) y el rango inferior porque en la prueba de población de P29 sólo se necesitan el parámetro −2, el límite de tamaño y las propiedades de los máximos de P21. Así \(p\le8\) y a lo sumo \(8-p\) marcas caen fuera de P.

Por P23 cada miembro de B ve a lo sumo cinco padres. Contando vecinos de los padres y luego los hijos tocados por los centros, se obtiene
\[
 l\ge 10+(10-p)z,\qquad
 |M|\ge5p-7|B|-8z+2e(B+Z)=14-2p+6z+2e(B+Z).
\]
Cada arista entre centros consume dos plazas, y la incidencia de un centro con un padre ya está descontada al calcular l. Si \(z\ge1\), P39 da
\[
 r\ge 5(14-2p+6z)-7(8-p)\ge44-3p,\qquad
 r\le36-2p-(9-p)z\le27-p .
\]
Contradicción para \(p\le8\). Así \(Z=\varnothing\).

A partir de ahora toda elección de y deja a lo sumo \(7-p\) marcas en \(L+R\), y \(p\le7\). En efecto si \(p'\le3\), se marcan al menos \(p-2\) padres. Si \(p'=4\), en \(J+y\) las cantidades \(b',z'\) de grados siete y ocho satisfacen \(b'+2z'=6\). Como cada grado ocho tiene a lo sumo cuatro padres, (9) da \(45\ge-62+20b'+35z'\), de donde \(z'\ge3\). Todos esos centros de grado ocho proceden de B marcados, además de los \(p-3\) padres marcados. Esto exige \(p\le5\) y deja incluso menos marcas en \(L+R\).

### Cota cuando dos padres activan una arista

Para padres distintos i,j, llamemos activado al par si después de quitarlos hay una arista en la capa de grado cinco. En ese caso tenemos un marco mínimo H por P16. Por P36, sin usar la hipótesis de ausencia de aislados, el número de bajos es
\[
 f=p+8-|N_B(i)\cup N_B(j)|\ge10 .
\]
En el cálculo de P38 el número de bajos en el prefijo del ala mínima es a lo sumo \(f-3\). Por tanto
\[
 N\le 15+2f .
\]
En efecto, con al menos un alto en el otro prefijo se obtiene \(a\le20+2(f-3)-2\), y sin él \(a\le10+f-3+14-2\), siendo \(N=a+3\). Toda arista entre hijos requiere un centro vecino de los dos y de sus dos padres, por P27. Además todo centro con al menos tres padres tiene un compañero adyacente con al menos tres padres comunes por P23. Dos de esos padres forman un par activado.

### Cuenta para una selección de hijos

Sea \(b_i\) la cantidad de centros con i padres y \(b_*=\sum_{i\ge3}b_i\). Trabajaremos con un conjunto F de hijos en uno de dos casos.

1. Todos los hijos salvo los tocados por algún centro de dos o más padres.
2. Elegimos un conjunto I de padres que no contenga ningún par activado que sean los dos padres de un centro con exactamente dos padres. Usamos sus hijos salvo los tocados por un centro de tres o más padres.

En ambos casos los hijos seleccionados son independientes. En la primera selección no tienen aristas a ningún hijo. En la segunda, dos hijos adyacentes exigirían un centro común que ve a sus padres, con lo que éstos formarían un par activado y quedarían excluidos por la selección. Para dos hijos de F con un vecino común u de R, éste tiene un compañero adyacente que ve a ambos. Tal compañero es de R, de \(L-F\) o es un centro de uno o dos padres. En efecto quitamos sus dos padres, o el único si son hermanos. Los hijos son aislados en la nueva capa baja. Esto es automático si sólo quitamos un padre o si no se activa el par. En otro caso no ven a ningún centro común de sus padres por la selección, y ver a otro hijo de la nueva capa también requeriría tal centro que los tocase. Quitando ahora uno de los hijos, la arista del otro con u exige un triángulo por P16 o P19. El tercer vértice no puede ser padre, y no era bajo antes de este último borrado, ya que el hijo restante era aislado. Por tanto ve a ambos hijos. Si es de L queda fuera de F por independencia. Si es centro ha perdido además al menos un padre, y no puede tener tres o más padres por la definición de F.

Fijemos y en \(U_3\) y contemos las cinco incidencias distintas de la del padre, para cada hijo de F. Los marcados cuestan a lo sumo cinco cada uno. Para los no marcados comenzamos por sus incidencias hacia R, dando una unidad de capacidad gratuita por miembro de R. Un miembro de R marcado con d hijos no marcados de F absorbe su propio exceso \((d-1)_+\). Si no está marcado y \(d\ge2\) distribuimos \(2/d\) por cada pareja de esos d hijos a un compañero que ve a esa pareja. El total distribuido es \(d-1\). Si el compañero es de R o de \(L-F\) está marcado por el argumento del diamante de P38.

Un receptor con a hijos no marcados de F puede recibir de cada vecino de R un total de a lo sumo \((a-1)_+\), pues \(\frac2d\binom{\min(a,d)}2\le(a-1)_+\). Un receptor marcado de R aporta entonces a lo sumo \((7-a)(a-1)_+\le9\), incluyendo su propio exceso. Un receptor marcado de \(L-F\) no aporta exceso propio y puede recibir a lo sumo \((6-a)(a-1)_+\le6\). Su marca no se había usado en F. Así los hijos marcados de F y los receptores marcados de R y \(L-F\) juntos cuestan a lo sumo \(9(7-p)\).

Un centro sin padres sólo tiene hasta siete incidencias directas. Un centro de un padre absorbe a lo sumo \(a+(6-a)(a-1)_+\le10\) entre directas y las asignadas por R. En la primera selección esto termina la cuenta. Como un centro con \(i\ge3\) padres toca a lo sumo \(6-i\) hijos, se tiene
\[
 5\left(l-5b_2-\sum_{i\ge3}(6-i)b_i\right)\le r+9(7-p)+7b_0+10b_1.
\]
Al sustituir \(l=5p-\sum i b_i,\ \sum b_i=p-2\), resulta
\[
 7-p+28b_0+20b_1+5b_*\le r\le42-5p+3b_* .
\]
La última cota usa \(r=N+4-2p-l\) y que cada centro tiene a lo sumo cinco padres. Así \(b_0=b_1=0\) porque \(p\ge4\).

Para la segunda selección quedan por contar los centros con dos padres y las aristas de hijos seleccionados a otros no seleccionados. Cada arista de este tipo desde un hijo sin marca en F se asigna a un centro que ve a ambos hijos y a sus dos padres, que necesariamente tiene sólo esos dos padres. Si el centro tiene a hijos no marcados de F y b vecinos en \(L-F\), el total de incidencias directas desde hijos no marcados de F, las asignaciones desde R y las aristas entre hijos que se le asignan es a lo sumo
\[
 a+(5-a-b)(a-1)_++\min(ab,5)\le8,\qquad a,b\ge0,\quad a+b\le5.
\]
Para superar cinco aristas entre los hijos de los dos padres se necesitaría un \(K_{2,3}\) entre ellos. Los cinco hijos, el centro y el padre del lado con tres hijos formarían un core de orden siete. El máximo ocho de la fórmula se comprueba para \(a=0,1,\ldots,5\), con máximos respectivos \(0,5,7,8,8,5\). Si los dos padres del centro no forman un par activado la última contribución es nula y el coste se reduce a siete. Obtenemos, escribiendo \(b_2^0\) para el número de estos últimos centros,
\[
 5|F|\le r+9(7-p)+8b_2-b_2^0. \tag{14}
\]

### Centros de tres o más padres

Si \(b_*>0\) hay un par activado con al menos dos centros en la unión de sus vecindades. Tenemos \(N\le2p+27\). Como \(l\ge3p+4-3b_*\), \(2e(B)\ge b_*\) y \(|M|\ge14-2p+2e(B)\), la regla (13) da
\[
 21-3p+10e(B)\le r\le27-3p+3b_*.
\]
Esto exige \(4e(B)\le6\), de donde \(e(B)=1,\ b_*=2\). Por consiguiente \(31-3p\le r\le33-3p\). El margen es a lo sumo dos, así que en (13) podemos usar cinco en vez de siete, por P39 con \(b=7-p\). Se deduce
\[
 r\ge5(16-2p)-5(7-p)=45-5p,
\]
y \(p\ge6\).

Además los dos centros grandes comparten al menos cuatro padres. En efecto \(r\le31-l\) y \(r\ge31-3p\) requieren \(l\le3p\). Los \(p-4\) centros de dos padres y los dos grandes han de ver en total al menos \(2p\) padres con multiplicidad. Así los dos grandes suman al menos ocho contactos. Por P23 si uno llega a cuatro necesita al otro como compañero que vea a todos sus padres.

Tras descartar los hijos que tocan los dos grandes quedan al menos \(5p-2(p-4)-12=3p-4\) hijos. Para formar I quitamos a lo sumo un padre por cada centro de dos padres. Si \(p=6\), cada uno de esos pares tiene al menos un extremo entre los padres comunes de los grandes salvo quizá un par entre los dos padres exteriores. Si los dos pares se intersecan basta quitar el padre común a ellos y se pierden a lo sumo cuatro hijos. Si son disjuntos y los grandes ven exactamente cuatro padres, se puede perder hasta seis hijos (dos y cuatro). En este último caso \(l=18\) y \(r\le13\). En cualquiera de los demás casos se pierden a lo sumo cuatro hijos. En (14), si se pierden seis como máximo y \(r\le13\), resulta \(40\le13+9+16\), imposible. Si se pierden a lo sumo cuatro resulta \(50\le15+9+16\), también imposible.

Si \(p=7\), hay tres pares. Si dos se intersecan basta quitar dos padres de hasta cuatro hijos cada uno. Si son disjuntos, al menos dos de los pares tocan a los cuatro o más padres comunes de los grandes. Se puede quitar en cada uno de esos dos pares un extremo con a lo sumo dos hijos, y en el tercero uno con a lo sumo cuatro. Quedan al menos nueve hijos y (14) exigiría \(45\le12+24\). Esto excluye los centros grandes.

### Sólo centros con dos padres

Entonces \(l=3p+4\). Si no hay par activado, tomamos todos los hijos en (14) y obtenemos \(r\ge17p-29\), contra \(r\le42-5p\). Si hay un par activado, \(N\le 2p+29\), luego \(r\le29-3p\).

Para \(5\le p\le7\), entre los \(p-2\) pares de padres de los centros hay dos que se intersecan, pues \(2(p-2)>p\). Quitamos ese padre común y después a lo sumo un extremo por cada uno de los otros \(p-4\) pares. Se pierden a lo sumo \(3+4(p-4)\) hijos, de modo que \(|F|\ge17-p\). Por (14) se requeriría
\[
 5(17-p)\le29-3p+9(7-p)+8(p-2)=76-4p,
\]
imposible para \(p\le7\).

Queda \(p=4,\ r\le17,\ l=16\). Si un solo centro tiene activado su par, quitamos uno de sus padres, perdiendo hasta cuatro hijos. Entonces (14) exige \(60\le17+27+15\). Si ambos tienen un padre común, se quita éste con a lo sumo tres hijos y (14) exigiría \(65\le17+27+16\). Quedan dos pares activados disjuntos. Ahora \(|M|\ge6\), y cada par i,j da un camino óptimo \(i,a,b,j\) como en P39. En efecto el único centro común w es bajo después de retirar i,j, pero no ve a otros padres. Cualquier arista de la capa debe triangularse y esto exige una arista ab entre hijos. Así cada y en \(U_3\) tiene dos marcas en \(\{i,a,b,j,w\}\), todas fuera de M y R.

Los dos conjuntos de cinco elementos son disjuntos porque los hijos tienen un solo padre. Se gastan al menos cuatro marcas fuera de M y R, contradiciendo \(r\ge30-7=23\) de (13).

Por tanto \(D=2\) es imposible. Con P27 y P28 quedan únicamente
\[
 \boxed{\,k=0,\quad
 \begin{cases}
 n\text{ par},& g=1,\ h=0,\ n\le82,\\
 n\text{ impar},&g=0,\ 0\le h\le1,\ n\le61-4h .
 \end{cases}}
\]

## H97. Raíz y normalización


Sean \(n=2m+\epsilon\), \(h=h(m)\). Por P40, \(m\ge14-\epsilon\), \(k=0\), \(g=1-\epsilon\), \(0\le h\le\epsilon\) y \(s=g+h\). P6 da un triángulo K de grado cinco en el marco H, con tres vecinos por vértice en cada uno de \(L_0=X,\ L_1=H-K\). Ambos son 3-degenerados, el segundo por herencia al retirar una arista activa. Sus tamaños son \(m-1,m-2+\epsilon\). Como \(p(X)=q-1=m+5+h\), su déficit ordinario es h. De \(e(H)=3|H|-3-s\) se quitan doce aristas por K. El déficit de \(H-K\) es s.

En las líneas 27–30 y 221–230 la constante de código H es \(\epsilon\). La cantidad de la tabla ex es
\[
E(U)=e(U)-3|U|+6+h-\epsilon.
\]
En particular \(f_z=-E(L_z)\) empieza en \(\epsilon,1\), incluso para el caso impar \(h=0\). Con \(a_z=m-|L_z|\), \(C\) marcado y \(d_z(v)=|N(v)\cap L_z|\), las líneas 93–105 calculan
\[
E(L_z+S)=-f_z+e(S)+\sum_{v\in S}(d_z(v)-3).
\]
Para \(t=|U|-m\) y profundidad 2 el límite de surplus es
\[
B(t)=\max(0,2t-\epsilon)-\epsilon\,[-2\le t\le2+\epsilon].
\]
P1, \(h(m-2)=h\) y la simetría por complemento dan la resta completa en ese intervalo. La igualdad se prueba directamente. Para \(t=m-2,m-1\), sea \(J\) un máximo de tamaño t y \(K'=V-J\). El mínimo en \(K'\) es al menos cinco por P1. Si fuera al menos seis, de \(2e(J)\le6t-12\) y la igualdad de los cortes se deduciría
\[
  2t+12\le8t-2e(J)=8|K'|-2e(K')\le2|K'|,
\]
imposible porque \(|K'|\le t+5\). Un vértice de grado cinco en \(K'\) aporta tres aristas a J y da igualdad en la cota de crecimiento de P1. Así \(h(m-2)=h(m-1)=h(m)\). Esta deducción por P1–P2 concuerda con P16. Fuera basta \(h\le\epsilon\) y el déficit ordinario no negativo hasta m. Para S por sí solo se usa el límite ordinario con el menor m posible, \(3|S|-6+\max(0,2(|S|-14+\epsilon)-\epsilon)\), también al tantear una fila. Los restos tienen al menos cuatro vértices antes del tanteo, pues el programa falla si \(a_z>10-\epsilon\). Ambos lados de cada consulta tienen entonces al menos tres. El filtro de core marcado de orden a lo sumo \(11-\epsilon\) es válido por \(3(11-\epsilon)<n+6\).

## Pelado y disyunción

Con \(Y=L_z+S,\ \bar Y=V-Y,\ r=m-|Y|\), las tres condiciones de la línea 119 justifican por separado la 3-degeneración de Y.

1. Si \(r\ge1-\epsilon\) y \(E(Y)\ge-\epsilon\), entonces \(|\bar Y|>|Y|\) y \(|\bar Y|\ge m\). Un core en Y impondría \(p(Y)=p(\bar Y)\ge|\bar Y|+6+h\) por P15, contra \(p(Y)\le |Y|+6+h\).
2. Si \(r\ge-\epsilon\) y \(E(\bar Y)>-\epsilon\), entonces \(|\bar Y|\ge m\) y \(p(\bar Y)<|\bar Y|+6+h\). P15 fuerza un core en \(\bar Y\).
3. Si \(E(\bar Y)>0\), se tiene directamente \(e(\bar Y)>3|\bar Y|-6\).

Se pelan los marcados de grado a lo sumo tres, manteniendo el resto intacto. Si queda un bloqueo W de marcados, alguno del resto tiene grado a lo sumo tres en \(L_z+W\). Para \(W=\varnothing\) se añade siempre esa demanda por herencia. Las líneas 123–128 comprueban además los cortes con ambas partes marcadas no vacías y ya bloqueadas. Sin un testigo de grado bajo en alguno de los dos restos habría dos cores disjuntos. Las líneas 163–167 conservan la unión de las opciones, incluidos ambos lados cuando proceda. No es preciso que el lado que proporciona un testigo para un corte sea el mismo que para otro.

## Enumeración e inducción

Cada demanda se satisface por un vértice x de un resto z con grado propio \(d\le3\), máscara marcada Q y \(u=8-d-|Q|\) contactos con el resto opuesto. Al retirarlo \(f'_z=f_z+d-3\) y \(a'_z=a_z+1\). Como \(a_z\ge1\) y \(B(t)\le0\) para \(t\le0\), tanto la retirada como la inserción en el opuesto dan \(3-f_z\le d\le3\) y \(0\le u\le3+f_{1-z}\). Por inducción \(f_z\in\{0,1\}\) y \(Q\ne\varnothing\). Las líneas 152–159 recorren todos esos grados y subconjuntos de posiciones con capacidad. State::take actualiza los contactos exactos.

Para todo S de tamaño l, las tres condiciones anticipadas son
\[
\begin{aligned}
 e(S)+|Q\cap S|&\le3l-3+\mathrm{small}(l+1) &&(l\ge2),\\
 E(L_{1-z}+S)+u+|Q\cap S|-3&\le B(l+1-a_{1-z}),\\
 E(L_z+S)+3-d-|Q\cap S|&\le B(l-1-a_z).
\end{aligned}
\]
Las dos primeras se calculan por mínimos sobre superconjuntos de \(W\subseteq Q\), la última por máximos sobre subconjuntos de \(W\cup(C-Q)\). En cada caso \(W=S\cap Q\) verifica S exactamente y el resto de comparaciones aplicables a S debilitan su desigualdad. La constante 10 para \(l<2\) no impone restricciones.

El precio de las listas sólo ordena las demandas. La simetría agrupa filas de iguales contactos y adyacencias coincidentes fuera del par, que admiten transposición y por tanto todas las permutaciones internas a la clase. La clave reserva 15 bits para la máscara y separa resto y grado. Sólo se agrupan opciones admisibles para la demanda ya elegida. Los estados hijos son isomorfos incluso si se intercambia una fila de la raíz con otra posterior, pues ningún filtro conserva un papel distinguido para K. La inferencia no supone simetrías del grafo original. Toda realización obliga a un hijo realizable y cada hijo aumenta en uno el número de marcados.

## Registros

| Argumentos | Nodos | Con ampliación | Hojas refutadas | Nodos de tamaño 14 | Tamaño 15 |
|---|---:|---:|---:|---:|---:|
| 0 2 | 2 764 530 | 403 871 | 2 360 659 | 882 | 0 |
| 1 2 | 894 521 | 165 371 | 729 150 | 26 | 0 |


En cada fila se cuentan las llamadas al motor. Una hoja es un estado que infringe una desigualdad necesaria o que deja sin testigo alguna demanda. Ni las salidas por límites ni una rama abierta constituyen hojas de refutación. En ambas paridades se agota el árbol, sin alcanzar tamaño quince. El procedimiento prueba por inducción desde las hojas que ninguna de las dos raíces es realizable. En efecto una realización de una raíz no refutada aportaría en cada etapa un testigo de la demanda elegida y, salvo permutación de gemelos, una realización hija.

## Conclusión

P10 cubre todos los órdenes de 16 a 26. Para cualquier orden restante P40 y la paridad determinan una de las dos raíces excluidas, incluso cuando \(h=0\) en orden impar. Es imposible por tanto que todos los cores se intersequen. El argumento de anclaje inicial convierte dos cores disjuntos en la partición afirmada.
