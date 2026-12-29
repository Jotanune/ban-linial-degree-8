# Ban–Linial en grado 8

**Teorema.** Todo grafo finito, simple, 8-regular y de orden \(n\ge16\) contiene dos conjuntos disjuntos no vacíos que inducen grado mínimo al menos cuatro. En consecuencia admite una partición interna no trivial. No se prescribe el tamaño de las partes.

La demostración es asistida por ordenador. [A60](AUDIT60.md) registra la revisión independiente de la cadena completa por otro agente. [A61](AUDIT61.md) verifica un control adicional del tramo final. El resultado no tiene formalización en Lean ni revisión externa. La [copia exacta revisada en A60](datos/active_a60.md.gz) conserva el cuerpo de esta demostración antes de añadir la guía de lectura y la conclusión editorial.

## Guía de la demostración

Suponemos que todos los 4-cores se intersecan. En una partición en dos subgrafos 4-degenerados minimizamos el número de aristas entre las clases. El lado que contiene un core es entonces un core entero. Al minimizar también su tamaño se llega a un triángulo K de vértices de grado cinco en un subgrafo H de mínimo cinco. Cada vértice de K tiene tres vecinos en cada uno de los dos conjuntos restantes. Los dos conjuntos admiten órdenes de eliminación de grado a lo sumo tres.

El cruce de estos órdenes limita el tamaño de un contraejemplo. La regularidad y el perfil de máximos inducidos restringen a continuación los grados que pueden aparecer en torno a las dos mitades. La última contradicción se obtiene marcando vértices. Cuando en un corte cada vértice marcado tiene ya cuatro vecinos propios, uno de los dos conjuntos restantes debe aportar un vértice de grado propio a lo sumo tres. Las aristas del grafo y los contactos entre los conjuntos permiten ensayar todas las formas de satisfacer esta obligación.

| Paso | Alcance e inferencia |
|---|---|
| P1–P7 y P9 | Perfil de densidad, corte óptimo, arista entre vértices ajustados y triángulo K. |
| P10 | Los dos generadores de [REGION.md](REGION.md) excluyen \(16\le n\le26\). |
| P11–P12 | El cruce da \(n\le125\), después \(n\le105\). |
| P15–P16 y P19–P21 | Primera arista en la capa de grado cinco y estabilidad del déficit. Se obtiene \(n\le98\). P21 toma de P8 el recuento de recorridos. |
| P22–P29 y P32 | Las cotas del cruce y de población dejan seis filas de parámetros, detalladas en [A60](AUDIT60.md). |
| P36–P40 | Se excluyen tres filas con \(D=2\). Quedan \(28\le n\le82\) en orden par y \(27\le n\le61-4h\), \(h=0,1\), en orden impar. |
| P30 y P41–P42 | En las tres filas restantes se fuerzan dos centros adyacentes de grado seis con al menos dos vecinos comunes de grado cinco en el complemento de un máximo de \(\lfloor n/2\rfloor-2\). |
| P43, P45–P46, P53–P54, P72, P81 y P83–P86 | Los centros forzados son imposibles en orden impar. |
| P44, P74–P75, P81 y P87–P90 | Los centros forzados son imposibles en orden par. |

Esta tabla resume la ruta de lectura. [A60](AUDIT60.md) distingue los argumentos locales de las conclusiones de las que realmente dependen. Las demás secciones conservan lemas auxiliares y ensayos expresamente descartados. Las restricciones condicionales de una sección sólo se usan en su ámbito. Los resultados de la [bibliografía original](FUENTES.md) son antecedentes. El cierre no necesita sus umbrales.

Para auditar los cálculos, véanse [AUDIT.md](AUDIT.md), [las instrucciones de reproducción](REPRODUCIR.md) y [el verificador](pruebas/reproducir.py). La auditoría A61 incluye una comprobación abreviada del paso de P40 a la contradicción a partir del mismo triángulo K.

## Hipótesis de contradicción

Se trabaja por contradicción en un grafo simple finito 8-regular sin partición interna de orden mínimo entre los de orden \(n\ge16\). Los lemas iniciales ni siquiera necesitan la minimalidad de \(n\). No se exige equilibrio.

## Hipótesis y equivalencia

Un core es un conjunto no vacío que induce grado mínimo al menos 4. Dos cores disjuntos se extienden a una partición interna eligiendo, entre las particiones que los mantienen en clases distintas, una que maximiza el número de aristas internas. Un vértice no anclado de grado propio \(i\le3\) ganaría \(8-2i>0\) aristas internas al cambiar de clase. Los anclados ya tienen cuatro vecinos propios. La necesidad es inmediata. En particular \(G\) es conexo y el complemento en vértices de cualquier core es 3-degenerado.

Si \(S\) es un core minimal por inclusión y \(T=V\setminus S\), se tiene \(e(T)\le3|T|-6\) para \(|T|\ge3\) por eliminación. Luego \(2|T|+12\le e(S,T)\le4|S|\). Si \(|T|<3\) la conclusión de masa también vale directamente. Además, \(S\) tiene grado mínimo exactamente 4, pues con mínimo 5 se podría borrar cualquier vértice. Borrando uno de grado 4 queda un conjunto 3-degenerado, luego \(e(S)\le 3|S|-5\).

## Testigo contra la hipótesis auxiliar de masa

En \(\mathbb Z/17\) se unen los pares cuya diferencia es un cuadrado no nulo. Hay ocho diferencias, estables por negación. El recuento en pruebas/masa.py para los tamaños 5, 6, 7, 8 da respectivamente 0, 0, 0, 187. Por simplicidad no hay cores menores de 5. El mínimo 8 supera \(23/3\), pero \(\{0,1,2,3,4,5,9,13\}\) y \(\{6,7,8,10,11,12,14,15\}\) son cores disjuntos. También \(K_{8,8}\) requiere al menos cuatro vértices de cada parte por core. La afirmación universal de masa pequeña falla.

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

## Dependencias iniciales

P1–P2 usan sólo la equivalencia, la regularidad y la ausencia de partición. Los extremos de las fuentes se tratan en FUENTES.md. Las secciones siguientes deducen la contradicción. La verificación se recoge en AUDIT.md.

## P3. Corte mínimo bajo doble 4-degeneración

Escribimos \(p(X)=4|X|-e(X)\), la mitad del corte. Minimizamos \(p\) entre particiones en dos conjuntos 4-degenerados y llamamos \(q\) al mínimo. El dominio no es vacío. Un core minimal por inclusión es 4-degenerado, pues al quitar un vértice queda un conjunto 3-degenerado. Su complemento es 3-degenerado. Ninguna partición admisible puede tener un lado vacío porque \(G\) no es 4-degenerado.

En un óptimo no pueden ser ambos lados 3-degenerados. Mover un vértice de grado propio a lo sumo 3 reduce \(p\) y añadir un vértice a un conjunto 3-degenerado deja un conjunto 4-degenerado. Por la hipótesis de intersección, un solo lado contiene un core. Este lado entero es un core, por el mismo movimiento. Entre los óptimos escogemos el que minimiza el orden \(c\) del lado que es core, denotado \(C\). Ponemos \(D=V\setminus C\), \(U=\{v\in C:d_C(v)=4\}\) e \(Y=\{z\in D:d_D(z)\le3\}\). Ambos conjuntos son no vacíos por degeneración.

1. Todo \(u\in U\) es esencial, es decir, \(C-u\) es 3-degenerado. En efecto el corte \(C-u,D+u\) sigue siendo admisible con el mismo valor, luego \(C-u\) no puede contener un core por la minimización de \(c\). Por ello \(D+u\) es un core y \(c\le |D|+1\).
2. Se sigue que \(d_D(y)=3\) y \(uy\in E\) para todo \(y\in Y,u\in U\). De aquí \(|U|\le5,\ |Y|\le4\). Todo \(u\in U\) tiene un vecino en \(U\), pues \(C-u\) tiene algún vértice de grado a lo sumo 3. Todo vecino de \(u\) en \(C\) es también esencial, ya que quitarlo hace que \(u\) pase a grado 3.
3. Para \(u\in U,y\in Y\), \(C-u+y\) es otro óptimo de tamaño \(c\) por el lado del core. Los dos lados son 4-degenerados por el punto 1. Se quitan cuatro aristas y se ganan cuatro, y el nuevo lado es un core porque \(y\) ve a todos los vértices de \(U\). En particular los puntos 1–3 se aplican de nuevo.

La cota de masa excluye \(K_5\). Además \(C\ne U\), pues de lo contrario \(|C|\le5\).

## P4. Distancia exacta a los cortes doblemente 3-degenerados

Existe un óptimo de P3 con lado core de orden \(c\) en que algún vértice \(h\) de grado 5 en \(C\) es vecino de un vértice de \(U\). Supongamos lo contrario para todos esos óptimos.

Si en \(U\) hay un camino inducido \(u,v,w\), el intercambio de \(u\) con \(y\in Y\) deja a \(v\) de grado 4 y sube a \(w\) a 5, contradicción. Luego cada componente \(L\) de \(G[U]\) es una clique. Como \(L+y\) es clique, \(|L|\le3\). En \(C\setminus L\), no vacío y 3-degenerado, existe un vértice \(h\) de grado a lo sumo 3. Tiene un vecino en \(L\) y no pertenece a \(U\). Por la suposición, \(d_C(h)\ge6\), lo que fuerza \(|L|=3\), \(d_C(h)=6\) y \(h\) completo a \(L\). El vértice \(h\) no ve a \(y\) por exclusión de \(K_5\). Al intercambiar un vértice de \(L\) con \(y\) baja a grado 5 y conserva vecinos de grado 4. Contradicción.

Para el \(h\) obtenido, \(C-h\) es 3-degenerado por P3. También \(D+h\), pues \(h\) tiene sólo tres vecinos en \(D\). Se alcanza \(q+1\), el mínimo posible para cortes doblemente 3-degenerados por P3 e integralidad.

Sea \((A,B)\) cualquiera de estos cortes de valor \(q+1\). Todo vértice de grado propio a lo sumo 3 tiene exactamente 3, ya que al moverlo el corte sigue siendo doblemente 4-degenerado y no baja de \(q\). El lado al que pasa es un core óptimo entero. En particular todos los vértices de grado 3 de ambos lados se ven a través del corte, y \(|A|,|B|\ge c-1\). La igualdad se realiza en \(A=C-h\).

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


## P8. Exclusión de todos los órdenes \(n\ge605\)

Este apartado usa sólo P1–P2 y la equivalencia inicial. La eliminación adapta la idea de Lin–Zeng y Ferudun. Aquí no se pierde un conjunto excepcional de vértices. Sólo se elimina una parte de la tercera capa. El control de caminos se prueba a continuación.

Supóngase \(n\ge605\). Sea \(j\ge6\) el menor entero con
\[
 N=\lceil n/2\rceil+3j-1 < 2\cdot3^{j-1}.
\]
Existe por crecimiento exponencial. Definimos \(\ell=3j-1,\ t=m-\ell,\ a=4\ell-10=12j-14\). Tenemos \(t\ge3\). En efecto si \(j=6\) es inmediato, y si \(j\ge7\), \(N\ge2\cdot3^{j-2}+3\) por minimalidad, de donde \(t=N-2\ell-\epsilon\ge 2\cdot3^{j-2}+4-6j\ge3\). P2 da un grafo \(H\) de orden \(N\), grados entre 5 y 8, \(2e(H)\le6N+a\) y
\[
 e_H(S)\le \sum_{v\in S} w(v),\qquad w(v)=d_H(v)-5,\quad |S|\le\ell.
 \tag{1}
\]

### Eliminación con testigos pequeños

Sean \(p,b,z\) los números de vértices de grados \(5,7,8\) en \(H\). Entonces \(b+2z\le p+a\). Quitamos sucesivamente tres conjuntos.

1. \(P_0\) son todos los vértices de grado 5.
2. \(P_1\) son todos los de grado residual 5 después de quitar \(P_0\).
3. \(P_2'\) son sólo los de grado residual 5 tras las dos rondas que tenían grado original 6 y cuyo único vecino borrado tenía grado original a lo sumo 7.

Cada conjunto es independiente y tras cada ronda el grado mínimo residual es al menos 5 si queda algún vértice. Para justificarlo, el testigo de un vértice borrado consta de él y, recursivamente, todos sus vecinos de capas anteriores con sus testigos. Hay exactamente \(w(v)\) vecinos anteriores al quitar \(v\). En las capas indicadas cada testigo tiene tamaño a lo sumo \(1,4,4\), respectivamente. Para la tercera, el vecino borrado debe pertenecer a \(P_1\) (de pertenecer a \(P_0\), el propio vértice habría estado en \(P_1\)), y tiene testigo de tamaño a lo sumo 3. Por inducción, en una unión de testigos ya validados cada arista se cuenta en su extremo posterior exactamente una vez, y se tienen tantas aristas como peso total. Una arista en la capa actual en la unión de los dos testigos extremos excedería ese peso, con a lo sumo 8 vértices. Tras cada eliminación, un grado residual menor que 5 daría un vértice \(v\) junto con los testigos de \(w(v)+1\) de sus vecinos borrados, con exceso positivo en a lo sumo \(1+4\cdot4=17\le\ell\) vértices. Ambas posibilidades contradicen (1). El uso de uniones evita contar dos veces los antecesores compartidos.

Tras eliminar \(u\) vértices en capas completas de las anteriores se han perdido exactamente \(5u\) aristas. La suma de \(6-d_{\rm residual}\) sobre los restantes es al menos \(4u-a\). Sólo los vértices de grado residual 5 contribuyen positivamente, con valor uno. Por tanto
\[
 Q=|P_0|+|P_1|\ge5p-a.
\]
Hay al menos \(4Q-a\) vértices de grado 5 residual tras las dos primeras capas. Entre ellos, a lo sumo \(b+z\) tenían grado original 7 u 8. Entre los de grado original 6, los excluidos de \(P_2'\) tienen un vecino de grado original 8 en \(P_1\), que sólo tiene cinco vecinos posteriores. Luego, con \(R=Q+|P_2'|\),
\[
 R\ge 5Q-a-b-6z\ge 24p-7a-4z.
\]
Por otra parte \(5(N-R)\le 6N+a-10R\). En consecuencia
\[
 p\le p_*+z/6,\qquad p_*=(N+36a)/120.
 \tag{2}
\]

### Densidad y recorridos

Sea \(F\) el subgrafo inducido por los vértices de grados originales 5 y 6. Para su orden \(M\) y su grado medio \(\bar d\) se tiene
\[
 M_0=N-p_*-a\le M=N-b-z\le N,\qquad
 \bar d\ge6-\frac{p+7b+8z}{M}\ge6-\frac{8p_*+7a}{M}=:d.
 \tag{3}
\]
En efecto, \(b+z\le p+a-z\le p_*+a\), y al sumar grados en \(F\) se pierden a lo sumo \(7b+8z\) incidencias. Usar \(p+7b+8z\le8p+7a-6z\) y (2). Los cálculos de abajo dan \(M_0>0\) y \(d>2\).

Por (1) todo subconjunto de a lo sumo \(\ell\) vértices de \(F\) induce a lo sumo tantas aristas como vértices. Afirmamos que esto implica
\[
 d(d-1)^{j-1}\le2M.
 \tag{4}
\]
Quitamos de \(F\) sucesivamente los vértices de grado a lo sumo 1, lo que no disminuye la media y deja un grafo no vacío, con \(M'\le M\) vértices, media \(D'\ge d>2\) y mínimo al menos 2. Entre dos vértices fijados, permitiendo que coincidan, hay a lo sumo dos recorridos de longitud \(j\) sin retroceso inmediato. En efecto la unión de tres recorridos distintos sería conexa con a lo sumo \(3j\) aristas. Un árbol permite uno a lo sumo. En un grafo unicíclico, los tramos hacia y desde el ciclo están determinados y, fijada la longitud, sólo hay dos sentidos posibles. Si existe un camino sin usar aristas del ciclo, éste es estrictamente más corto que cualquier recorrido entre esos extremos que sí las usa. La unión tendría así más aristas que vértices y a lo sumo \(3j-1=\ell\) vértices, imposible.

Para contar por abajo, partimos de una arista orientada uniforme y en cada paso elegimos uniformemente un vecino distinto del anterior. La arista orientada de cada paso sigue siendo uniforme por suma sobre sus posibles predecesoras. Denotemos por \(\pi(W)\) la probabilidad del recorrido \(W\). Por concavidad del logaritmo el logaritmo del número de recorridos es al menos
\[
 \mathbb E\log(1/\pi(W))=\log(M'D')+
 (j-1)\frac{\sum_v d_v\log(d_v-1)}{M'D'}
 \ \ge\ \log(M'D')+(j-1)\log(D'-1),
\]
donde \(d_v\) son los grados residuales y \(x\log(x-1)\) es convexa para \(x\ge2\) pues su segunda derivada es \((x-2)/(x-1)^2\). Comparar con \(2(M')^2\) prueba (4).

### Contradicción numérica sin dependencia asintótica

Si \(j\ge7\) entonces \(23N\ge23(2\cdot3^{j-2}+3)\ge144(12j-14)=144a\). La segunda desigualdad vale en 7 y crece la diferencia a partir de ahí. Esto equivale a \(10p_*+9a\le2N\). En (3) da \(M_0>0\) y \(d\ge4\), en contradicción con (4) porque \(2M\le2N<4\cdot3^{j-1}\).

Si \(j=6\), entonces \(320\le N\le485\) y \(a=58\). Para verificar \(d(d-1)^5/(2M)>1\) basta mirar los extremos \(M_0,N\) y en cada uno los extremos \(N=320,485\). En efecto, primero con \(N\) fijo y después sobre cada frontera expresando \(N\) como función afín de \(M\), se tiene \(d=D_0-E/M\) con \(D_0\) constante y \(E>0\). En las dos etapas \(d>2\) por monotonía y los valores extremos. La derivada logarítmica de la razón respecto a \(\log M\) es
\[
 (D_0-d)(1/d+5/(d-1))-1,
\]
decreciente, luego el mínimo está en un extremo. Los siguientes números son racionales, con cotas inferiores estrictas en la última columna, verificables en pruebas/cota.py.

| \(N\) | \(M\) | \(d\) | razón mayor que |
|---:|---:|---:|---:|
| 320 | \(3629/15\) | \(13276/3629\) | 1,003 |
| 320 | 320 | \(10151/2400\) | 2,321 |
| 485 | \(48667/120\) | \(222698/48667\) | 3,298 |
| 485 | 485 | \(34987/7275\) | 3,976 |

Esto contradice (4) en ambos casos. Se concluye la existencia de partición interna para todo \(n\ge605\) por este argumento auditado en AUDIT.md.


## P9. Reducción de la capa de grado 5

Usamos primero cualquier \(H=C+y\) de P6, sin minimizar \(r\). Escribimos \(P=H_5\) y llamamos activo a \(v\in P\) si \(H-v\) es 4-degenerado. Por P3, la condición equivale a que \(H-v\) sea un core óptimo de tamaño \(c\), ya que \(X+v\) es 3-degenerado y \(p(H-v)=q\). La componente de \(y\) es activa y lo mismo vale para la componente entera de cada activo.

**Activación de ciclos** (V4–V5 de VARIACIONAL.md). Sea \(L\) una componente activa y \(S\ne\varnothing\) disjunto de \(L\) sin aristas hacia \(L\), en \(H\). Si \(X\cup S\) es 4-degenerado, entonces
\[
 e(S)<\sum_{v\in S}(d_H(v)-4).
\]
En efecto, para \(v\in L\) el lado \(X\cup S\cup\{v\}\) es 4-degenerado y \(v\) tiene grado propio 3. El otro es subconjunto de \(H-v\), 4-degenerado. El semitamaño del corte es \(q+\sum_S(d_H-4)-e(S)\). Si fuese a lo sumo \(q\), tendría que ser óptimo y el segundo lado sería un core de tamaño \(c-|S|<c\), imposible.

En particular, cualquier otra componente de \(P\) con ciclo, tomada como \(S\), da un 5-core en \(X\cup S\). Todo 5-core de \(H\) debe entonces tocar \(S\) y contenerlo entero, porque cada vértice de \(S\) sólo tiene cinco vecinos en \(H\). De ahí la activación de toda la componente. Recíprocamente, cada componente activa tiene mínimo 2 y contiene un ciclo. Si \(W\) es un 5-core propio de \(H\), contiene \(L\) y sus vecinos. Aplicando la desigualdad a \(H\setminus W\) queda \(p(W)\ge q\), luego \(3|W|\ge2q\). Eliminar cualquier componente árbol de \(P\) deja algún 5-core (pues si todos la tocasen, sería activa). Aun tras pelar hasta mínimo 5 se pierden por ello a lo sumo \(\lfloor(N-8-2s)/3\rfloor\) vértices.

**Intento descartado de desempate**. Para este cálculo elegimos, entre todos los pares óptimos \(C,y\) de P3 con \(|C|=c\), uno con el menor \(|P|\). No se exige ahora que \(|U|\) sea mínimo. Sea \(L_*\) la unión de las componentes activas. Se intentó probar \(|L_*|\le6\).

Tomemos \(x\in X\) de grado a lo sumo 3 en \(X\). El argumento de P6 vale a la vez para todas las componentes activas. Si no las ve enteras, \(d_H(x)=5\) y \(S=N_H(x)\cap P\) cubre todas las aristas de \(L_*\). Para cada \(v\in R=L_*\setminus S\), \(x\) es un exterior de grado 5 hacia \(H-v\). El nuevo \(H'=H-v+x\) está en el dominio del desempate. Al contar vértices de grado 5, \(x\) reemplaza a \(v\), los de \(S\setminus N(v)\) salen de la capa y entran los de \(N(v)\cap H_6\setminus N(x)\). Por tanto, con \(d_v=d_{L_*}(v)\) y \(k_v=|N(v)\cap H_6\setminus N(x)|\), se tiene
\[
  |S|-d_v\le k_v\le5-d_v .
\]
Esta cuenta por sí sola no fuerza \(d_v=2\). El término \(d_v\) del lado izquierdo es esencial, pues los vecinos comunes conservan su grado. Por ello la cota 6 queda como hipótesis por verificar, no se usa en los descartes.


**Tamaño de la unión activa** (V6 de VARIACIONAL.md). La unión \(L_*\) completa tiene a lo sumo 13 vértices, sin el desempate fallido. En efecto un exterior \(x\) con \(d_X=2\) los ve todos, y uno con \(d_X=3\) toca cada arista. En el segundo caso \(S=N(x)\cap L_*\) tiene a lo sumo cinco vértices y \(R=L_*\setminus S\) es independiente. Cada vértice de \(S\) tiene un vecino en \(S\) porque toda arista está en un triángulo. Si \(|S|\le4\), \(2|R|\le4|S|\) basta. Si \(|S|=5\) y \(|R|\ge9\), las al menos 18 aristas hacia \(R\) dejan a lo sumo siete incidencias internas en \(S\). Por falta de aislados, \(S\) induce un camino de tres vértices más una arista disjunta. Toda vecindad de \(R\) en \(S\) contiene una arista interna. Por ello el centro del camino y un extremo de la arista disjunta cubren con sus vecindades a \(R\). Sólo disponen de \(3+4\) vecinos fuera de \(S\), contradicción.


## P10. Descarte finito de configuraciones pequeñas

Se han excluido los órdenes 16 a 26. El detalle reproducible está en [REGION.md](REGION.md). Es una reducción por P3, P6, P7 y P9, con generación de un subgrafo inicial y de sus posibles extensiones. Cada poda tiene una implicación necesaria concreta. Se registra por separado el dominio efectivamente agotado y su auditoría. Sin el análisis del código y de cobertura, el mero recuento no establece nada sobre grafos omitidos.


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

Si no hay igualdad, elijamos j con \(u(j)>v(j)\), \(u(j+1)<v(j+1)\). Tomamos \(i=\max(u(j+1),v(j))\), que es estrictamente menor que \(u(j)\) y que \(v(j+1)\). Al pasar de j a \(j+1\), Z pasa de 3-degenerado a contener un core y W cambia en sentido contrario. Antes del paso, el complemento de W es 3-degenerado y W se hace 3-degenerado al quitar el vértice que cambia de lado. También el complemento de Z se hace 3-degenerado al quitarlo. Esto prueba todas las afirmaciones.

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

En el cruce también \(p(W)\ge n-|W|+5\) y \(p(W)\ge |W|+1\). En el cruce estricto W contiene un core y al quitar un vértice queda 3-degenerado. En el empate W es 3-degenerado y al mover el siguiente vértice de A hacia W surge un core. Ese vértice tenía a lo sumo cuatro vecinos en el complemento de W, que queda 3-degenerado tras perderlo. En ambas situaciones los lados tienen orden al menos 5 por \(p(W)\ge q\) y el rango de n. De aquí, con \(\Delta=k+j+d-l-h\), se obtiene
\[
 a\le10+l+k+d-s-\max(0,\Delta-2-s,g-3-s-\Delta).
\]
El lado derecho es no decreciente en l y k por separado. El recuento entero en pruebas/cross_count.py sustituye ambos por los máximos admisibles anteriores. Basta \(0\le u\le g\le s\le32\) por P11 y \(n>93\), y \(0\le d\le\min(u,38)\). El máximo obtenido para \(2a+3+g\), aplicando también P11, es 105. Para \(u=g\) se obtiene a lo sumo 93. La cota es más débil de lo necesario para unirla sin más con P10.


## P13. Alcance de las retiradas ajustadas

Sea \(A,B\) un óptimo de P3 con lado core A, sin exigir orden mínimo. Escribamos \(k=|A|-c\), \(P=A_4\), y tomemos \(y\in B\) de grado propio \(d\le3\). Entonces
\[
 |P|\le k+5 .
\]
En efecto, si P contiene una arista, P5 da \(d=3\) y todo vértice de \(P\setminus N(y)\) está aislado dentro de P. Se pueden pasar todos estos vértices a B simultáneamente conservando la admisibilidad y q. El lado de y no es un core, luego se han pasado como máximo k. Si P es independiente y tiene al menos \(k+1\) vértices, cualquier elección de \(k+1\) de ellos al pasar a B obliga a que el lado de y sea un core por el mínimo c. Toda elección contiene al menos \(4-d\) vecinos de y. Esto da
\[
 |P|\le (k+1)-(4-d)+(8-d)=k+5.
\]

Más generalmente, a partir de A se pueden pasar a B, de uno en uno, vértices de grado propio 4 no adyacentes a y hasta que no quede ninguno elegible. Mientras tanto el lado de y no es un core y se conserva q, luego el proceso se detiene tras a lo sumo k pasos. Si R es el resto de A, todos sus ajustados ven a y, que conserva \(8-d\) vecinos en R. Así \(R+y\) tiene grado mínimo 5. R es el mayor subconjunto de A con grado interno mínimo 4 y con grado interno al menos 5 para todos sus vértices no adyacentes a y. Ningún tal subconjunto pierde su primer vértice en el proceso.

La primera desigualdad explica por qué las capas ajustadas grandes sólo son posibles lejos del mínimo c. Aún no excluye los casos de transición. No se usa P13 para justificar P1–P12.


## P14. Coste del pivote en el cruce

En el prefijo P de A de P11 llamemos terminales a los vértices que tienen grado 5 en H y tres vecinos en \(A-P\). El número L de estos terminales satisface
\[
 L\le 3+(p(Z)-q)+(p(W)-q).
\]
Para un conjunto 4-degenerado T que contiene un core, la suma de \((4-d_T(v))_+\) está acotada por \(p(T)-q\). En efecto, pelar todos los vértices de grado menor que 4 ahorra al menos esa suma, y al final queda un core 4-degenerado cuyo complemento es 3-degenerado.

En el cruce estricto, con y el vértice siguiente en B, \(Z+y,W\) son 4-degenerados y contienen cores. Para cada terminal v, sus grados en Z y W suman 7 porque ve dos vértices de \(K+P\) y tres de B. Por tanto
\[
 L\le p(Z+y)+p(W)-2q+d_P(y)
 = p(Z)+p(W)-2q+4-d_{K+Q}(y).
\]
Todo vértice de B ve al menos cuatro en \(K+B\), y al eliminarlo quedan a lo sumo tres vecinos posteriores. Esto da la cota. En el empate, con x el siguiente en A, se usan \(Z+x,W+x\). Se obtiene
\[
 L\le p(Z)+p(W)-2q+8-d_Z(x)-d_W(x)+d_P(x)
 =p(Z)+p(W)-2q+d_{A-P}(x)-d_K(x),
\]
que basta. El argumento no cuenta automáticamente los vértices con un sucesor en el prefijo, cuyos dos grados pueden ser 4 y 5.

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


## P17. Distancia a los prefijos exteriores

Sea X un máximo 3-degenerado de tamaño \(t_0=m-1+k\) de P16 y \(H=V-X\). Para \(S\subseteq H\) pongamos
\[
 w(S)=\sum_{v\in S}(d_H(v)-5),\qquad \psi(S)=e(S)-w(S).
\]
Si \(\psi(S)>0\), \(X+S\) contiene un core por P15, pues tiene al menos \(m\) vértices y \(p(X+S)=q-1+|S|-\psi(S)\). En particular, \(H-S\) es 3-degenerado. Si además \(X+S\) es 4-degenerado, la eliminación hasta su mayor core quita a lo sumo \(|S|-1-\psi(S)\) vértices, ya que cada pérdida reduce p al menos en uno y el valor final es al menos q.

Manteniendo ambas hipótesis, en todo orden de eliminación de X con a lo sumo tres vecinos posteriores, entre los primeros \(|S|-\psi(S)\) vértices, si existen, al menos uno debe tocar S. Si no lo hicieran se podrían eliminar todos en \(X+S\), contradicción. En particular, al excluir en H la vecindad de los primeros j vértices de ese orden, dos vértices de grado original 5 no pueden estar a distancia a lo sumo j dentro del subgrafo de grados originales 5 y 6 que queda. En efecto, un camino de longitud mínima \(r\le j\) entre todos los pares de tales vértices es inducido, tiene los interiores de grado original 6 y satisface \(\psi=1\). Unido a X es 4-degenerado quitando el camino desde un extremo. La conclusión también se aplica a un camino entre dos vértices consecutivos de grado 5 de cualquier camino más largo.

Para cualquier subconjunto \(S\subset H\) con \(0\le j=|S|-1+k\le t_0\) y un prefijo Q de esa longitud, se tiene además
\[
 e(S,Q)\ge\psi(S)+D_Q,
\]
donde \(D_Q\) es el déficit de eliminación de Q en X. Se aplica el máximo de orden m a \((X-Q)+S\) y se usa \(e(X-Q)=3|X-Q|-6-h+D_Q\). Esto no precisa 4-degeneración de \(X+S\).

## P18. Dos cortes equilibrados auxiliares

Sean \(U\subset H,\ W\subset X\) con órdenes enteros lo más próximos posible a la mitad de sus conjuntos respectivos. Escribamos \(b_H(U)=e(U,H-U)\) y análogamente para X. Como en P11, la suma de los semicortes de \(U+W\) y \(U+(X-W)\) es
\[
 q-1+b_H(U)+b_X(W).
\]
Los dos tamaños están entre m y \(m+1\) para orden impar. Para orden par ambos son m salvo cuando ambos órdenes de las alas son impares, caso en que uno difiere en una unidad. P1 y \(a_m=3\) dan una cota inferior \(2q_0-\eta\) a la suma, con \(\eta=1\) en esta última excepción y cero en los demás casos. En consecuencia
\[
 b_H(U)+b_X(W)\ge q_0+1-k-\eta.
\]
Vale para todas las elecciones, incluidas las que minimizan separadamente los dos cortes. Es una condición sobre subgrafos de un hipotético contraejemplo, sin exigir que la partición final sea una bisección.



### Simetría de las alas en orden impar con k nulo

Cuando \(g=0\) se tiene \(q=q_0\). Escribimos \(\beta(J)\) para el mínimo de \(b_J(U)\) con \(|U|=\lfloor |J|/2\rfloor\). Para \(I\subseteq K\), sean \(J=A+I,\ R=B+(K-I)\). Sabemos que \(p(J)=q-\delta_I\) con \(\delta_I=1\) para \(I=\varnothing,K\) y cero en los demás casos. Repitiendo P18 resulta
\[
 \beta(J)+\beta(R)\ge q+\delta_I.
\]
En particular, **alguna de las dos alas** \(A,B\), denotada por T, cumple \(\sum_{I\subseteq K}\beta(T+I)\ge4q+1\).

Si hay igualdad para I, dos bisecciones minimizantes cualesquiera de J y R producen en las dos orientaciones cortes globales de semicoste \(q_0\). En cada uno, todo vértice de la clase menor tiene al menos tres vecinos propios, y los de la mayor al menos cuatro por P1. Para un vértice de J con grado \(d\) allí, que tenga \(r\) vecinos propios en su bisección local, la suma de las dos cantidades globales es \(2r+8-d\). Si J es par el vértice está una vez en cada tamaño y se exige \(r\ge\lfloor d/2\rfloor\). Si es impar se exige \(r\ge\lceil d/2\rceil\) en la mitad mayor y \(r\ge\lceil d/2\rceil-1\) en la menor. Todo esto se aplica igualmente a R.

## P19. Pérdida máxima hasta un subgrafo de mínimo 5

Sean X y H como en P17, \(N=c+1,\ s=g+h\). Todo \(J\subseteq H\) no vacío de grado interno mínimo 5 satisface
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

## P26. Colisiones de la segunda capa cuando no hay grados altos

En el caso \(k=1\), sea U un máximo de orden \(m-2\), \(J=V-U\). Consideremos la subclase en que todos los grados de J son cinco o seis. Sea P la capa de grado cinco y L sus vecinos de grado seis. Por P16 cada uno de L tiene un único padre en P, y P y L son conjuntos independientes. Escribamos \(R=J-(P+L)\) y \(r_v=d_L(v)\) para \(v\in R\).

Para cualquier v de R y cualesquiera dos de sus vecinos a,b en L hay otro vértice de R adyacente a v y a ambos. Se quitan primero de J los padres de a,b, una o dos eliminaciones, y después a. Los vértices incorporados al exterior aportan tres aristas cada uno y mantienen el mínimo cinco en lo restante hasta ese momento. En la nueva capa, la arista vb debe triangularse por P19. El tercer vértice está en R porque b sólo ve en J a su padre y a miembros de R.

Así \(r_v\le5\). Si \(r_v\ge4\), entre sus a lo sumo dos vecinos en R alguno tiene que ver a todos sus vecinos de L, pues dos conjuntos propios no cubren todos los pares. Para \(r_v=5\) se forma una pareja v,w adyacente con idénticos cinco vecinos S en L. Para \(r_v=4\) el compañero también tiene cuatro, porque uno con cinco ya usa su única plaza en R para su gemelo. Dos parejas con al menos tres contactos comunes en L y disjuntas en R son imposibles por el core de orden siete.

Fijemos una pareja v,w con cinco contactos S. Tomemos dos miembros de S, denotemos por I sus padres y por T a todos los miembros de S con padre en I. Al pasar I, esos dos miembros y v,w al exterior se excede la densidad de P15. En efecto I y los dos miembros aportan tres aristas cada uno, y v,w aportan dos cada uno hacia U y otras cinco entre sí y hacia esos dos miembros. Así el resto ha de ser 3-degenerado. También lo es después de quitar todo T. Los padres restantes conservan cinco vecinos y los de L restantes conservan al menos cuatro. Un primer paso de eliminación exige por tanto otro z de R con al menos tres contactos en T. No puede tener cuatro o más contactos en L, pues su pareja daría el core prohibido. Por tanto tiene exactamente tres, todos dentro de T.

En particular T siempre tiene al menos tres vértices. Como S tiene cinco, sus tamaños por grupo de hermanos sólo pueden ser 5 o bien 4 y 1. En efecto un grupo de dos es imposible y tampoco puede haber dos grupos de uno.

Sea z el vértice anterior para una elección en el grupo grande y sean a,b,c sus tres vecinos en L. Tiene exactamente tres vecinos en R. Cada pareja de a,b,c debe aparecer con z en uno de ellos. Ninguno puede ver a los tres, pues formaría con z una pareja que da un core de orden siete usando v,w. Por tanto los tres son \(z_{ab},z_{bc},z_{ca}\), con las incidencias indicadas. No hay aristas entre ellos. Si por ejemplo se unen \(z_{ab}\) y \(z_{ac}\), los ocho vértices \(v,w,z,z_{ab},z_{ac},a,b,c\) forman un core.

Cada uno de estos tres vecinos de z tiene exactamente dos contactos en L. Para \(z_{ab}\), el vértice a ya tiene sus cinco vecinos de R entre \(v,w,z,z_{ab},z_{ac}\) y para b sucede lo mismo cambiando el último por \(z_{bc}\). Si \(z_{ab}\) viera un nuevo miembro de L, debería compartirlo y compartir a con algún vecino en R. Esto es imposible porque v,w están saturados, z no ve ese nuevo miembro y \(z_{ac}\) no es adyacente.

Para parejas distintas con cinco contactos, los grupos de seis vértices de R así identificados son disjuntos. Los tres contactos en L de cada z tienen sus cinco vecinos en R ya especificados, entre ellos sólo una pareja de grado cinco hacia L. Ningún otro grupo puede usar z o uno de sus tres vecinos reservados, pues ello exigiría que esa otra pareja tocase alguno de los tres contactos. Si hay t parejas de ese tipo, contando las aristas de L a R obtenemos
\[
 25|P|=5|L|\le 4|R|-5t
\]
porque cada grupo aporta \(2\cdot5+3+3\cdot2=19\) en lugar de 24 y fuera de los grupos cada vértice aporta a lo sumo cuatro.

### La igualdad con cuatro contactos es imposible

No puede darse que todos los vértices de R tengan cuatro vecinos en L. Agrupémoslos por igualdad de dichos vecindarios. Cada grupo tiene al menos dos vértices, porque cada uno tiene un compañero adyacente con el mismo vecindario. Tiene a lo sumo tres, pues cuatro con el mismo vecindario darían un core de orden ocho. Como cada miembro de L ve exactamente cinco vértices de R, ve un grupo de dos y uno de tres.

Fijemos un grupo de dos \(v,w\), un contacto \(a\in L\) del grupo y su padre p. Al quitar p y luego a de J queda una capa de grado cinco donde la arista vw debe triangularse por P16. El tercer vértice no puede ser de P. Tampoco de R, pues cualquier vértice de R con v y w como sus dos vecinos en R debería tener a uno de ellos por compañero con el mismo vecindario en L. Por tanto es otro hijo de p también adyacente al grupo. Esto demuestra que los cuatro contactos del grupo se reparten por padre sólo como cuatro o como dos y dos. Ahora los cinco hijos de un padre fijo se cuentan una vez cada uno en los grupos de dos, con contribuciones siempre pares. Contradicción.

En orden par con \(k=1\) se tiene \(h=0,\ |P|=4,\ |R|=m-22\). La cuenta anterior exige \(|R|\ge25\), y la igualdad obligaría a que todos los contactos en R fueran cuatro. Por tanto, en esta subclase sin grados 7 ni 8 se requiere \(n\ge96\).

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

## P30. En el caso simétrico hay dos triángulos con arista común

Si \(g=0\) existe un marco mínimo en que dos triángulos de la capa de grado cinco comparten una arista.

Supongamos lo contrario. En un marco mínimo \(H\) con triángulo bajo K y exterior X todo \(x\in X_3\) ve a los tres de K. Si sólo viera dos, en \(K+X\) por P7 habría dos triángulos bajos con esa arista común. Esto vale para cada triángulo del marco. Los vértices activos están todos en triángulos y hay a lo sumo cinco, pues un solo x los ve todos. No puede haber dos triángulos disjuntos. Si dos se cortaran en un solo vértice v, formarían cinco bajos F con seis aristas. Para cada uno de los dos triángulos K, en el marco opuesto \(K+X\) todo vértice de grado tres en el exterior \(H-K\) ve a K entero. Existe al menos uno y no puede pertenecer a F. El único vecino de v en H fuera de F debe pues ver a ambos triángulos. Junto con F y con x se obtienen siete vértices con al menos \(6+5+5=16\) aristas, contra P1. Así en cualquier marco mínimo con aristas bajas sólo hay un triángulo K y el resto de bajos son aislados.

P11 y P16 permiten ahora una primera cota. Para el cruce entre las dos alas, sean \(l_1,l_2\) los números de bajos, \(j_1,j_2\) los de altos, excluyendo K. Cada bajo del prefijo requiere al menos dos incidencias desde altos anteriores, por lo que \(2l_i\le3j_i\). Como \(j_1+j_2\le8-h\), se tiene
\[
 a\le10+l_1+l_2-h\le22,\qquad N=a+3\le25.
\]
El argumento del cruce sin exigir \(n\ge37\) es válido aquí, pues no usa la cota de exceso de P12 ni la tabla de capas. En efecto \(p(Z)\ge9+l_1+l_2+j_1+j_2+h\) por P15 si Z tiene al menos m vértices, y en otro caso basta \(p(Z)\ge q\).

Consideremos el complemento J de cualquier máximo de tamaño \(t_0-1\). Ningún vértice de grado seis tiene dos vecinos de grado cinco. En efecto al quitar uno de los dos se formaría una arista baja en un marco mínimo y el vértice quitado, ahora de grado exterior tres, no vería al otro, por la independencia inicial. Hemos probado que tiene que ver el triángulo entero.

### Un paso antes del marco

Sea U cualquier máximo de tamaño \(t_0-1=m-2\). En \(J=G-U\) de orden \(M=N+1\), los padres P de grado cinco son independientes, y los vértices de grado seis con padre tienen uno solo, como acabamos de demostrar. Escribamos L para el conjunto de hijos, \(L_v=N(v)\cap L\) para los de padre v y \(R=J-P-L\). A los grados siete los llamaremos centros. Sean b el número de centros y z el de grados ocho.

Para cada padre v, al retirarlo de J la capa de grado cinco consiste en \(P-v\) y \(L_v\). No hay aristas entre esos dos conjuntos. Así \(L_v\) es independiente salvo si activa un triángulo, y en ese caso tiene sólo las tres aristas de dicho triángulo. A lo sumo un padre activa un triángulo. En efecto, sea y un vértice de grado tres en U. Por P21 existe y su grado hacia J es cinco. Si v activa el triángulo K, entonces en \(U+v\) o bien y tiene grado tres y ve a todo K, o bien es de grado cuatro y ve al menos dos miembros de K. Este segundo hecho se debe a que en el marco opuesto \(K+U+v\) ha de tener grado al menos cinco y no puede tener grado cinco viendo a uno solo de K, por la unicidad del triángulo activo. Así y gasta al menos tres incidencias en \(v+K\), y dos bloques de este tipo serían disjuntos.

Para cualquier par de padres podemos retirarlos, manteniendo el mínimo cinco en lo restante y un exterior 3-degenerado exacto. Toda nueva arista baja sigue necesitando triángulo por el argumento de P19. Por tanto los centros w tienen \(r_w=d_P(w)\le5\) y si \(r_w\ge3\) tienen un vecino que es centro y ve a todos sus padres. Aquí para tres se aplica la regla de la terna de P23 y para cuatro o más la de los omitidos. La prueba completa del límite cinco en P23 vale en este nivel, pues sólo requiere la independencia inicial de P, el padre único de cada hijo, la triangulación tras dos y la desigualdad P15 al agregar seis padres y dos centros.

Una arista entre hijos de padres distintos que no toque al único triángulo posible requiere un centro vecino de ambos hijos y de ambos padres. En efecto retiramos los dos padres y miramos el tercer vértice del triángulo obligado. No puede ser uno de P ni uno de L al no existir más aristas entre hermanos que las del triángulo activo. Además un grado ocho no baja a cinco. Con dos padres, un centro puede testificar a lo sumo cinco aristas. Seis exigirían que sus otros cinco vecinos fuesen dos hijos de un padre y tres del otro y se realizase el bipartito completo entre ellos. Los cinco, el centro y el padre del grupo de tres formarían un core de orden siete. Para \(r_w=3,4,5\) hay a lo sumo tres, dos, uno de sus vecinos utilizables, respectivamente, descontando el centro compañero.

Con \(D=2+2h\), la contabilidad exacta de P16 es
\[
 6M=61D+\sum_{w\in J_7}(60-10r_w)+\sum_{w\in J_8}(120-10r_w)
        -2e(L)+2e(R).
\]
En L hay como máximo doce aristas que toquen al triángulo activo, incluidas las tres del propio triángulo, porque cada vértice del triángulo usa una incidencia con su padre. Para las demás usamos los testigos anteriores. Así
\[
 156\ge 6M\ge98+122h+\sum_{w\in J_7}c_{r_w}
           +\sum_{w\in J_8}(120-10r_w)+2e(R),
 \quad (c_0,\ldots,c_5)=(60,50,30,24,18,10). \tag{10}
\]
Si no hay padre activador se sustituye 98 por 122. Se deduce \(h=0\) y \(|P|=2+b+2z\). Tampoco hay grados ocho, pues cada uno cuesta al menos 40, de modo que si existe alguno \(z=1,\ b\le1,\ |P|\le5\), y su coste de al menos 70 resulta excesivo.

### Los centros de J

Hay a lo sumo cinco centros en J. Los de cinco padres, si existen, tienen todos los mismos padres y son dos o tres. En efecto cada uno tiene un compañero de su tipo. Dos grupos distintos producirían dos parejas con al menos tres padres comunes por \(|P|\le7\), prohibido por el core de siete. Cuatro en el mismo grupo darían un core de ocho.

* No hay cuatro o más centros en total. Sin centros de cinco padres costarían al menos 72 frente al presupuesto de 58. Con dos de cinco padres, el coste mínimo sería 56 sin contar \(2e(R)\), e incluso ese caso requiere al menos dos aristas entre los centros. Si son tres de cinco padres, gastan 30 más al menos cuatro por sus aristas. Sólo cabe un cuarto con al menos tres padres. Con tres padres necesita otra arista entre centros, y con cuatro sus padres estarían entre los cinco compartidos por el trío, formando un core de ocho.
* Con tres centros, si ninguno tiene cinco padres, los tres deben tener cuatro. Gastarían 54 más al menos cuatro por sus aristas. Uno de ellos usaría dos plazas para compañeros, de modo que no podría proporcionar la arista entre hijos que se le ha concedido al tomar \(c_4=18\). Esto excede el presupuesto. Por tanto, si hay tres centros, al menos dos de ellos ven a los cinco padres.

Volvamos a cada marco mínimo H con un triángulo K. Al agregar a H cualquier \(x\in X_3\) se obtiene un J del tipo anterior y x es padre activador. H tiene a lo sumo dos grados siete, porque si en J hay tres centros, al menos dos ven a x. No tiene grados ocho. Por tanto fuera de K hay a lo sumo cinco bajos de H. Usando esta cota para cada ala, P11 da \(a\le20,\ N\le23\).

Con dos centros en J, si no tienen ambos cuatro padres, sus dos costes de (10) suman al menos 48 por la regla del compañero, que supera lo disponible pues \(6M\le144\). Si los dos tienen cuatro, ambos ven a x. Así H tiene a lo sumo un grado siete. Repitiendo el cruce \(a\le18,\ N\le21\). Ahora \(6M\le132\) sólo permite cero o un centro en J. De haber uno, w, tiene dos padres. Al menos tres exigirían un compañero, y uno o menos costaría al menos 50.

### Descarte de un grado siete en H

Si se da ese grado en H, w no ve a x. En J hay tres padres x, u, v, el centro w con padres u,v, trece hijos y \(M=22\), por (10) y \(N\le21\). Son cinco hijos de x, a saber K y otros dos, de conjunto C, y cuatro hijos de cada uno de u,v. En R quedan w y cinco vértices de grado seis.

Cada uno de C tiene cinco vecinos en R. En efecto no hay aristas de hermanos que lo toquen, y una arista hacia hijos de otros padres exigiría un centro que viese a x. En H ambos son aislados de la capa baja. Si dos aislados de esa capa comparten un vecino de grado seis, éste tiene otro vecino del mismo grado que ve a ambos. Basta retirar un aislado y aplicar la triangulación de P19 como en (7).

Por (10), \(e(R)\le2\). Si w no toca a C, los otros cinco de R son vecinos comunes de C y requieren al menos tres aristas entre ellos. Si w toca a C, sólo puede testificar cuatro aristas entre hijos de u y v, pues para esas dos familias dispone en total de cuatro plazas a lo sumo. Con esta corrección en (10) se tiene \(e(R)\le1\), cuando hay al menos tres vecinos comunes de grado seis de C, imposible de nuevo.

Por tanto todos los marcos con triángulo tienen sólo tres bajos fuera del triángulo. El cruce da \(a\le16,\ N\le19\), con lo cual (10) excluye todo centro en J. También obliga a que **todo** J active un triángulo, pues \(6M\le120<122\). En resumen \(16\le N\le19\).

### Dos padres

Todo J tiene ahora dos padres x, v y todos los restantes grados seis. Si x activa el triángulo K, escribamos \(C=L_x-K,\ D=L_v\), de tamaños dos y cinco. No hay aristas de C a D por falta de centro. Los únicos posibles enlaces entre familias diferentes de L tocan a K. En H, cada vértice de C tiene cinco vecinos en R, cada vértice de D tiene cinco en \(K+R\) más su padre v. El tamaño de R es \(s=N-11\), entre cinco y ocho.

Para \(H=J-x\) el exterior \(X=U+x\) sólo tiene un vértice de grado tres, x. Si hubiera otro y, vería a K y no a x. La regla de los dos padres obliga a que y vea a dos de los tres bajos externos a K, y al que omite le deja cinco hijos de grado seis. Esos cinco no tocan a los dos bajos que ve y, por falta de centros. Si x e y omiten bajos distintos, los tres bajos tienen vecindarios disjuntos en los vértices de grado seis, lo que requeriría al menos quince de éstos, frente a \(N-6\le13\). Así ambos omiten a v. Entonces y sigue siendo de grado tres en \(U+v\). Al agregarlo al marco \(J-v\), los tres de K pasan de seis a siete, imposible en un J. El mismo argumento se aplica al marco opuesto de K, de manera que \(H-K\) también tiene un único vértice de grado tres.


### Comprobación local de la forma de dos padres

Se comprueba el último caso en pruebas/rigid30.cpp. Sólo se necesita llegar al contador de índice seis, que exige la 3-degeneración de \(A=H-K\). La letra q del programa denota el padre v no activador. Allí s es el tamaño de R, sin relación con el parámetro de P6. Para cada uno de los dos miembros de C sea \(R_i\) su conjunto de cinco vecinos en R. Hasta permutar R basta fijar \(\alpha=|R_1\cap R_2|\) entre \(10-s\) y cinco. El grafo en la intersección no tiene aislados, por la observación de los dos aislados en H usada arriba.

Se genera el grafo en \(T=K+R\). Tiene
\[
 e(T)=\tfrac12\big(6(s+3)-3-10-25\big)=3s-10
\]
aristas, descontando las incidencias hacia x, C y D. Se fijan las tres de K. En rows se recorren las filas de la matriz superior hasta completar las otras \(3s-13\), con bloques K, \(R_1\cap R_2\), \(R_1-R_2\), \(R_2-R_1\), resto de R. Dentro de cada bloque basta un representante con cadena de la matriz superior lexicográficamente máxima. Al fijar una fila se ponen primero los unos en columnas consecutivas del mismo bloque con prefijos iguales. Si el vértice de la fila y el inmediato anterior son del mismo bloque y tienen el mismo prefijo hasta antes de ambos, el sufijo del anterior no puede ser menor que el actual. Las dos condiciones se siguen de intercambiar las dos columnas con sus filas. El grado total de cada vértice de T en J ha de ser seis.

Para cada \(d\in D\) queda por fijar \(W_d=N(d)\cap T\) con cinco miembros. Se aplican las siguientes restricciones necesarias.

* \(W_d\cap K\) no tiene tamaño uno. Tras quitar v de H los vértices de K, C y D son los bajos, y d sólo ve bajos en K. Se aplica P19. Por la unicidad del grado tres de A, exactamente un vértice entre D y R ve a los tres de K.
* \(W_d\cap(K+R_i)\) no tiene aislados para ninguno de los dos i. Se quitan de H el padre v y el miembro correspondiente de C. Son dos aislados no adyacentes y queda mínimo cinco. La capa baja contiene K, D, el otro de C y \(R_i\), sin otros vértices. Cada arista desde d requiere un triángulo dentro de esta capa por P19.
* \(W_d\cap W_{d'}\) no tiene aislados para \(d\ne d'\). Se retira v de J y luego d, ambos de grado cinco en el momento de retirarlos. Ahora los vecinos bajos de \(d'\) son exactamente \(W_d\cap W_{d'}\). De nuevo se usa P19. En particular, si un vértice de \(W_d\) necesita al menos dos incidencias desde D, debe tener un vecino en \(W_d\).

En leaves se forma la lista con esas condiciones individuales, descartando vértices con grados imposibles. En children se recorren los multiconjuntos de cinco filas de la lista en orden, respetando las intersecciones, las capacidades (want) y los vértices que requieren todas las filas restantes (need). En test se exige que el único grado tres de A tenga un vecino de grado cuatro, necesario por la 3-degeneración tras quitarlo. Se pela A. No se usa ningún criterio posterior.

El registro datos/rigid30.log tiene una fila DONE por cada \((s,\alpha)\). Con GCC C++20 se reproduce compilando pruebas/rigid30.cpp y ejecutando el binario con ambos enteros como argumentos. Sólo para \(s=8\) se completa algún caso tras los filtros de las filas. Los contadores desde índice cuatro, en orden de \(\alpha=2,3,4,5\), dan \(7465,4021,722,4892\) antes de test, \(261,60,0,123\) tras el filtro del grado tres y cero en los cuatro casos tras pelar A. Por tanto tampoco puede darse la forma de dos padres. El ámbito de esta contradicción es la ausencia de triángulos bajos con arista común en todos los marcos mínimos cuando \(g=0\).

## P31. Dos conjuntos densos y el soporte de sus contactos

Llamamos saturado a un grafo 3-degenerado sobre \(t\ge3\) vértices con \(3t-6\) aristas. Al eliminar en cualquier orden de 3-degeneración siempre se quitan vértices de grado exactamente tres mientras queden al menos cuatro, y los tres últimos forman un triángulo. Denotamos por \(R(T)\) los vértices que pueden estar en el triángulo final de una eliminación de T. Para \(t\ge4\) son también los de todas las posibles últimas cliques de cuatro.

**Estructura de R.** Si \(t=3\) el conjunto \(R(T)\) es el propio triángulo. Si \(t\ge4\), el grafo inducido por \(R(T)\) es un 3-árbol. En este segundo caso sus cliques de cuatro forman una componente por intersección en triángulo de las cliques de cuatro de T. En efecto dos órdenes de eliminación se pueden unir por transposiciones admisibles de vértices consecutivos, pues el primer vértice de un orden se puede adelantar en el otro sin perder la cota superior de grado, y se prosigue por inducción. Cada cambio de última clique de cuatro comparte tres vértices con la anterior. Recíprocamente, si una clique final es posible, otra que comparta un triángulo con ella se puede conseguir colocando el vértice nuevo justo antes de esa clique en la eliminación. En el orden inverso de construcción el vértice nuevo tiene tres vecinos en el triángulo y por tanto no toca a ninguno de los vértices que salta al adelantarlo. Los cinco últimos permiten acabar con cualquiera de las dos cliques. Así se llega a toda la componente.

Partiendo de una clique final y recorriendo la componente en orden conexo se añade como mucho un vértice cada vez, unido a un triángulo anterior. No tiene más incidencias hacia los anteriores, pues se superaría \(3t'-6\) en un subgrafo de T de orden \(t'\). Esto prueba la afirmación.

Para \(a\in T-R(T)\), al eliminar cualesquiera vértices distintos de a de grado a lo sumo tres, hasta que no se pueda, queda un conjunto saturado con a como único vértice de grado tres y los demás de grado al menos cuatro. No se puede llegar a un triángulo y en todo momento existe algún vértice de grado tres por degeneración y saturación. Por tanto una sola arista entre dos conjuntos saturados disjuntos, si ambos extremos quedan fuera de sus respectivos R, da un core uniendo los dos conjuntos obtenidos con esos extremos protegidos.

**Regla de soporte.** Sean I y J saturados disjuntos. Si \(I\cup J\) es 3-degenerado, en alguno de los lados **todos** los extremos de las aristas entre los lados están en un mismo triángulo final posible de ese lado. En efecto, eliminemos en la unión hasta que un lado tenga tres vértices. Si ya los tiene al principio basta ése. Antes de llegar a ese punto, todo vértice tiene al menos tres vecinos en su propio lado y sólo se quitan vértices de grado propio tres que no ven el otro. Los dos lados siguen saturados y todavía no se ha perdido ninguna arista entre ellos. El triángulo obtenido tiene la propiedad anunciada.

Esto da una restricción de capacidad y posición en cualquier hipotético contraejemplo. Sean \(t=|I|+|J|\) y \(d=e(I,J)\). Si \(G[I+J]\) contiene un core y \(t\le m\), P15 da
\[
 t+12-d=p(I+J)\ge n-t+6+h .
\]
Por tanto si \(2t<n-6+h+d\) y \(t\le m\) es obligatoria la regla de soporte. En particular para \(t\le m-3\) vale siempre, tomando la conclusión trivial si \(d=0\). También es aplicable sin la restricción de tamaño cuando se conoce un core disjunto de la unión.

Si I y J son segmentos iniciales de construcción en sendos grafos saturados A y B, sus triángulos finales realizables son también realizables en A y B, respectivamente, pues basta comenzar la eliminación quitando el resto. Así una arista de \(A-R(A)\) a \(B-R(B)\) requiere que para cualquier elección de estos segmentos que contenga sus extremos, o bien \(t>m\) o bien \(2t\ge n-6+h+d\). Lo mismo vale si hay dos extremos no adyacentes en cada uno de los dos segmentos.

### Dominio de aplicación en los órdenes del cruce

Para \(g=h=0\), A y B de P11 son saturados. El orden obtenido al concatenar la construcción de A, el triángulo K en cualquier orden y la eliminación de B tiene todos los segmentos iniciales máximos. Los números de vecinos anteriores son
\[
 0,1,2,\ \underbrace{3,\ldots,3}_{m-3},\
 4,\ \underbrace{5,\ldots,5}_{m-3},\ 6,7,8 .
\]
En efecto, \(f(t)=3t-6\) en todo \(3\le t\le m\) por monotonía de h, y la otra mitad viene dada por regularidad. En el cruce pueden usarse arbitrariamente órdenes de construcción que comiencen por distintas cliques de \(R(A)\) y \(R(B)\). Para todos los pares de segmentos iniciales de las dos construcciones, cada uno de longitud al menos tres, se tiene la alternativa anterior entre la condición de soporte y los límites sobre t y d. Cuando alguna de las alas no es saturada, la misma alternativa sigue siendo válida para cualesquiera dos conjuntos saturados disjuntos que se encuentren.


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


## P33. Obstrucciones de dos ciclos en la capa de grado seis

En esta sección \(g=0\). Sea U un máximo de tamaño \(m-1-r\), con \(r\ge2,\ h(m-1-r)=h(m-2-r)=h\) y \(m-2-r\ge3\). En particular para \(r=2\) bastan P20–P21 y si \(h=0\) no hay hipótesis adicional sobre el déficit. Se escribe J para su complemento. En \(J_6\), la capa de grado seis de J, consideramos un subgrafo S de orden \(t=r+2\) con \(t+1\) aristas. El término biciclo se usará aquí para un grafo de ese tamaño, conexo y de mínimo dos. Los resultados son los siguientes.

* Para \(r\ge5\) no existe S.
* Si \(r=3\), no hay \(K_{2,3}\) en \(J_6\). Las únicas formas que se dejan para S son una pareja de triángulos con vértice común, o un triángulo y un cuadrado con arista común. Requieren un testigo en \(J_7\cup J_8\).
* Si \(r=4\), sólo quedan dos cuadrados con arista común, dos triángulos disjuntos unidos por una arista, o un triángulo y un cuadrado con vértice común. En la primera y última formas el testigo está en \(J_8\), y en la segunda en \(J_7\cup J_8\).

### Del biciclo a un óptimo

Por P1 todo subconjunto R de \(J_6\) con \(|R|\le r+1\) tiene \(e(R)\le|R|\), pues cada vértice aporta dos aristas hacia U. Para S con al menos \(t+1\) aristas, el mismo argumento para \(m+1\) da exactamente \(t+1\), ya que \(a_{m+1}=4\). Un vértice de grado menor que dos o una componente separada dejarían un subconjunto propio con más aristas que vértices. Por tanto S es un biciclo. Tiene dos vértices de grado tres y los demás de grado dos, o un único vértice de grado cuatro y los demás de grado dos.

El conjunto \(C=U+S\) tiene tamaño \(m+1\), valor q y es 4-degenerado. En efecto S es 2-degenerado por la condición sobre subconjuntos propios, o por sus grados, y U es 3-degenerado por P1. Si C fuese 3-degenerado violaría P15. Así C es un core óptimo de tamaño c por P3. Sea y un vértice de grado a lo sumo tres en \(V-C\). Tiene grado tres allí y ve a todos los ajustados, entre ellos todos los vértices de grado dos de S. Sea \(Q=S+y\) y \(d=d_S(y)\). Entonces
\[
  t-2\le d\le5,\qquad d_J(y)=d+3,\qquad
  H=C+y,\quad X=V-H
\]
forman el marco de P6. La notación del marco no supone que se haya minimizado el número de ajustados. Por P16 sus aristas de grado cinco siempre están en triángulos de grado cinco. Esto ya excluye \(t\ge8\).

### El coste de los triángulos

Sea \(R=Q\cap H_5\). Además de y, son de R exactamente los vértices i de S con \(d_S(i)+[iy\in E]=3\). Toda arista de R que no tiene triángulo en R necesita uno con tercer miembro en U de grado cinco en H. Como \(\delta(G[U])\ge3\), ese miembro tiene exactamente dos vecinos en Q. Se necesita un vértice distinto de U por cada arista de ese tipo. Llamemos E a su conjunto. Para cada i de R se exige
\[
 d_E(i)\le d_U(i),
\]
donde el lado derecho es dos para i en S y \(5-d\) para y.

Por P6 y P16 la capa baja de H tiene una cubierta de a lo sumo cinco vértices, obtenida de un vértice de grado tres de X. Si I es el conjunto omitido por esa cubierta en R, es independiente. Para cada arista de E que toca I hay que incluir su tercer vértice distinto. Por tanto es necesario que
\[
 |R|-|I|+\left|\{e\in E:e\cap I\ne\varnothing\}\right|\le5 .
\]
Es una condición del propio par \(S,N_S(y)\).

Para reproducir el pequeño cálculo se recorren los biciclos de órdenes cinco, seis y siete. En caso de dos vértices de grado tres, se sigue cada cadena de grado dos desde ellos. Resultan tres caminos de longitudes \(a\le b\le c\) con \(a+b+c=t+1\) y \(b\ge2\), entre esos dos vértices, o dos ciclos de longitudes \(3\le a\le b\) unidos por un camino de longitud \(c=t+1-a-b\). La última forma con \(c=0\) da el caso del único vértice de grado cuatro. En cada dibujo se prueban los subconjuntos de tamaño a lo sumo cinco que incluyen a todos los de grado dos. Se comprueba también \(e(T)\le\sum_{i\in T}(d_J(i)-5)\) para cada \(T\subset Q\) de orden a lo sumo \(t-1\), por P1 aplicado a \(U+T\), y se descarta un core contenido en Q por la cota de masa, pues \(|Q|\le8\). El cálculo de `pruebas/bike_support.py` con `pruebas/bike.py` queda en `datos/bike_support.log`. Con t de cinco a siete, y con los tipos en el orden de las conclusiones de P33, deja los siguientes valores posibles de d
\[
 \begin{array}{c|c|c}
 t&\text{tipo}&d\\\hline
 5&\text{ciclos }3,3,\ c=0&4,5\\
 5&\text{caminos }1,2,3&4\\
 6&\text{caminos }1,3,3&5\\
 6&\text{ciclos }3,3,\ c=1&4,5\\
 6&\text{ciclos }3,4,\ c=0&5
 \end{array}
\]
No hay supervivientes para siete. En particular, si se parte de un máximo U para el que ya esté fijada una extensión exacta y se encuentra una de las formas anteriores, **todo** vértice que pueda iniciar la eliminación del exterior del nuevo óptimo C debe cumplir la regla calculada.


## P34. Caminos y ciclos mixtos en las tres familias

Sean \(r\ge1\), \(b=t_0-r\ge3\), \(h(b)=h(m)\), U un máximo de tamaño b y \(J=V-U\). Por P1 U es 3-degenerado y J tiene mínimo cinco. Escribamos \(P=J_5,\ F=J_6,\ w(v)=d_J(v)-5,\ \psi(S)=e(S)-\sum_S w(v)\). No se requiere \(g=0\).

**Lema de tamaño.** Para \(S\subset P\cup F\) minimal por inclusión con \(\psi(S)>0\) se cumple
\[
 |S|\ge r+2.
\]
En la igualdad, si \(p=|S\cap P|\), todo primer vértice y de la eliminación de \(J-S\) con grado a lo sumo tres satisface, para \(t=|S|\ge5\),
\[
 d_S(y)\ge t-2+p,\qquad d_J(y)\ge t+1+p .
\]
En particular \(t\le7-p\) en la igualdad.

En efecto S es conexo, y la minimalidad obliga a \(d_S(i)\ge w(i)+1\). Salvo la excepción que se detalla a continuación, \(\psi(S)=1\). En otro caso \(d_S(i)\ge w(i)+\psi(S)\) para cada i, y la suma implica \((t-2)\psi(S)\le \sum_S w\le t\). Para \(t\ge5\) basta. Para \(t=2\) es inmediato por simplicidad y para \(t=3\) exigiría \(\sum_S w\le1\) por simplicidad, en contradicción con la desigualdad anterior. Para \(t=4\), sólo queda la excepción \(K_4\) en F con \(\psi=2\). En esa excepción \(t\ge r+2\), pues si \(t\le r+1\) se tendría \(|U+S|\le t_0+1\le m+1\) y \(e(U+S)=3|U+S|-6-h+2\), contra P1. En lo sucesivo sólo hace falta tratar \(\psi=1\).

Para \(\psi=1\) la suma de las diferencias \(d_S(i)-w(i)-1\) es \(2-p\). Así \(p\le2\). Con dos padres es un camino entre ellos, con interiores de F. Con un padre es un ciclo por él o un camino que lo une a un ciclo, con todos los demás de F. Sin padres es un biciclo de P33. El conjunto \(U+S\) es 4-degenerado. En S se puede elegir un i con \(d_S(i)=w(i)+1\) y quitarlo con grado cuatro en la unión. A continuación cada subconjunto restante no vacío contiene un j con \(d(j)\le w(j)+1\), pues \(e\le\sum w\) y \(w\le1\). Al final queda U.

Como \(e(U+S)=3(b+t)-6-h+\psi(S)\), por P1 se tiene \(b+t>m\) y por P15 la unión contiene un core. Su complemento ha de ser 3-degenerado. Aplicando P3,
\[
 q\le p(U+S)=q-1-r+t-\psi(S).
\]
Esto prueba la primera desigualdad. Si \(t=r+2\), \(U+S\) es un core óptimo entero, y los vértices de S ajustados son los de grado \(w(i)+1\) en S. Sea y como en el lema. Al añadirlo a S se gana al menos dos en \(\psi\). Si en \(S+y\) se suprimen dos vértices y queda un conjunto R de orden \(t-1\), se cumple \(\psi(R)\le0\). En efecto \(U+R\) tiene tamaño \(t_0+1\). Para \(k=0\) se usa P1. Para \(k=1\), P1 da \(\psi(R)\le1\), y en la igualdad \(U+R\) es el complemento de un máximo de tamaño m. Éste debe ser 3-degenerado por P15 en su lado opuesto y el hecho de que \(p=m+6+h\). P16 impone entonces mínimo cinco en \(U+R\), luego \(d_R(i)\ge w(i)+2\) para todo i de R. Al sumar se requiere \(\sum_R w\ge2|R|-2\). Si y tiene peso tres y \(|R|=4\), esta cuenta por sí sola puede dar igualdad, pero y no puede tener cinco vecinos dentro de una cuaterna. En los demás casos \(\sum_R w\le |R|+2\) lo impide para \(|R|\ge4\), con la misma observación si hace falta.

Por ello y no puede omitir dos ajustados de S, pues al retirarlos de \(S+y\) se pierde a lo sumo dos en \(\psi\). Si omite uno i, todos los vecinos de i en S deben tener \(d_{S+y}(j)-w(j)\ge3\), ya que al retirar i y un vecino con diferencia a lo sumo dos también se perdería a lo sumo dos. Si S tiene \(t-(2-p)\) ajustados, todos los demás tienen diferencia dos en S. O bien y ve a todos los ajustados, o bien para omitir uno tiene que ver a algún no ajustado, puesto que i tiene un vecino. Si hay más ajustados basta el límite de una omisión. Esto demuestra \(d_S(y)\ge t-2+p\). Para \(t\ge5\) hay dos ajustados adyacentes salvo en el biciclo \(K_{2,3}\). En efecto en un camino son todos ajustados, en un grafo con un solo ciclo aparece al menos una arista ajustada en el ciclo, y en un biciclo la independencia de los vértices de grado dos exigiría que sus dos incidencias llegaran a los dos de grado tres, dejando sitio para a lo sumo tres vértices de grado dos. Si hay arista ajustada entonces \(d_{J-S}(y)=3\) por P5, como se requería.

En el caso restante \(K_{2,3}\) basta excluir \(y\in P\). De estar en P, \(d_S(y)\ge3\) y \(\psi(S+y)\ge4\). Al quitar dos ajustados de S la pérdida es a lo sumo cuatro. Como el resultado debe tener \(\psi\le0\), y ha de ver exactamente a los tres ajustados. Al quitar ahora uno de éstos y uno de los dos de grado tres de S se pierde únicamente tres, contradicción. Esto concluye todas las cotas.

**Restricción local.** Para \(r=3\), cada miembro de P tiene vecinos en F mutuamente a distancia al menos tres en F. Dos a distancia dos ya darían un ciclo de cuatro por un padre. Dos a distancia tres exigen que los cuatro vértices del camino de longitud tres tengan un vecino común de grado siete u ocho en J. Para \(r\ge4\) estos vecinos están a distancia al menos cuatro en F. Si \(r=4\) y la distancia es cuatro, los cinco vértices del camino tienen un vecino común de grado ocho en J. De igual manera, dos padres distintos no pueden unirse con un camino de longitud cinco con interiores de F cuando \(r\ge4\). En cada caso se aplica el lema al conjunto indicado. No hay cuerdas que reduzcan su tamaño mínimo, pues ya se tendría un subconjunto propio con exceso positivo. Para un ciclo por un padre los demás vértices son todos ajustados no aislados y se usa P5.


## P35. Dos ampliaciones consecutivas en el caso simétrico

Si \(g=0\), desde **cada** marco mínimo H de P6 hay un vértice activo v tal que el core \(H-v\) se puede ampliar dos veces seguidas, conservando el valor q y la doble 4-degeneración. En particular existe un óptimo cuyo lado core tiene al menos \(c+2\) vértices.

En efecto, si C y D son un corte óptimo de P3 con lado core C, cualquier \(z\in D_4\) puede incorporarse a C. El grado de z en \(C+z\) es cuatro y se conserva q y la 4-degeneración, así como la condición de core entero. Una segunda ampliación es posible si \(D-z\) tiene un vértice de grado cuatro. En particular, si no hay dos pasos posibles desde C, entonces
\[
  D_4\text{ es una clique},\qquad e(D_4,D_5)=0. \tag{10}
\]
Dos vértices no adyacentes de \(D_4\) se pueden añadir sucesivamente. También se puede añadir un grado cuatro y después un vecino de grado cinco.

Sea \(K\) un triángulo de la capa activa de H y sea \(X=V-H\). Supongamos que no existen dos ampliaciones desde ninguno de los tres óptimos \(H-v,\ v\in K\). Entonces (10) vale para \(D=X+v\) para cada uno. El conjunto \(X_3\) es no vacío e independiente por P16 y P20. Cada uno de sus miembros ve al menos dos vértices de K por P6. Si hubiese dos, verían un mismo v y estarían en la clique \(D_4\) para \(D=X+v\), imposible. Sea \(X_3=\{x\}\) y \(S=N(x)\cap K\). Existe un vecino w de x de grado cuatro en X, pues en \(X-x\) hay un vértice de grado tres por P20 y la 3-degeneración.

Para cada \(v\in S\), x tiene grado cuatro en \(X+v\). Por (10) ningún vecino de x de grado cuatro en X toca a S, y cada vecino de grado cinco en X ve toda S. Por P7, \(H'=X+K\) tiene mínimo cinco y es otro marco mínimo. Así w ha de tocar a K, lo que fuerza \(|S|=2\) y \(N(w)\cap K=K-S\). Ambos x,w tienen grado cinco en \(H'\). Su arista debe estar en un triángulo de esa capa. No hay un tercer vértice en K, ni puede ser un vecino de grado cinco en X por lo visto sobre S. Si fuera otro vecino de grado cuatro en X, al quitar x ese vecino y w serían dos vértices adyacentes de grado tres en \(X-x\), contra P21 aplicado a la eliminación de los dos. No hay otros vecinos posibles. Esta contradicción prueba la afirmación, incluso restringiendo v a cada triángulo fijado.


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

## P41. Estrellas de grado seis a un paso del marco

Sea Y un máximo de orden \(m-2\), \(J=V-Y,\ P=J_5\). Tomemos u,v adyacentes de \(J_6\), con un conjunto no vacío S de **todos** sus vecinos comunes en P. Pongamos \(s=|S|\). Entonces \(s\le5\). Cada \(y\in Y_3\) que omite a u y v tiene que ver a S y si ve a uno solo de u,v tiene que ver al menos \(s-1\) padres de S.

En efecto para \(i\in S\), \(Y+i+u+v\) es un core óptimo entero por P16, aplicándolo a la arista uv de la capa baja de \(J-i\). Son ajustados u,v. En \(Y+u+v,J-u-v\) ambos lados son 3-degenerados y el semicorte es \(q+1\). El primer lado se pela empezando por u,v y el segundo por i y después por el complemento del core anterior. P4 da la primera exigencia, ya que cada miembro de S es de grado tres en el segundo lado. Para \(i,j\in S\) distintos, \(Y+i+j+u\) y \(Y+i+j+v\) son cores óptimos de nuevo por P16, usando en \(J-i\) las aristas \(ju,jv\). Esto da la segunda exigencia.

**Si \(s\ge4\), todo \(y\in Y_3\) ve a u o a v.** De lo contrario en \(J+y\) los miembros de S son hijos del padre y, independientes de grado seis y comunes a dos vértices u,v de grado seis. Si hay un tercer vértice t de grado seis adyacente a u,v y a parte de S, es el único posible de grado seis. Si viese a cuatro de S, estos cuatro con u,v,t,y darían un core. En otro caso elegimos cuatro de S, incluyendo primero los que ven a t si existe. Para cada a de esos cuatro que no forma con u,v un triángulo con vecino común de grado seis, al retirarlo junto con u,v en \(J+y\) el resto tiene mínimo cuatro. Sólo habría que excluir otro padre que viese a dos de los tres. Ningún padre ve a u ni a v a la vez que a a, pues a tiene un solo padre, y los únicos padres posibles comunes a u y v estaban en S, todos ahora de grado seis. La misma prueba de P37 aplicada a \(Y-y,J+y\) da el testigo \(y_a\). Si hay un único a basta el caso de tres vecinos de t de P37, si hay dos o tres valen los casos correspondientes con los hijos de padre común, y si hay cuatro bastan los dos testigos hermanos de P39. Contradicción.

**Si \(g=0\)** hay más restricciones. Para \(s=3\), si \(y\in Y_3\) omite a u y v, entonces \(N_Y(y)=\{z_i:i\in S\}\) es independiente y los \(z_i\in Y_4\) ven a \(S-i\) y omiten a i,u,v. En efecto y es ajustado en \(C_i=Y+i+u+v\), ahora de orden c. En \(C_i\) debe ver a otro ajustado por P3, distinto de i que tiene grado cinco. Ha de ser un \(z_i\in Y_4\) porque \(Y_3\) es independiente por P21. P3 obliga a \(z_i\) a ver a \(S-i\), que es de grado tres en el exterior. Son tres vecinos distintos y si dos de ellos se ven, forman un core con y,u,v y los tres padres. Los contactos de S con Y quedan completamente prescritos.

Para \(s=5,\ g=0\), todo vértice de \(Y_4\) también ve a u o a v. Supongamos que z los omite. Por P7 en \(J-i\), para cada par distinto \(i,j\in S\) el conjunto \(Y+i+j+u+v\) tiene mínimo cinco. Entonces z ve al menos cuatro padres y omite exactamente uno i. Es ajustado en \(C_i\) y necesita vecino ajustado, necesariamente de Y. Éste puede ser de grado cuatro en Y y omitir a i,u,v, con lo que también vería a cuatro padres. Si es de grado tres, para ser ajustado tiene que ver a un solo centro y omitir a i, por la primera parte. También ve a cuatro padres. En ambos casos los dos ajustados adyacentes y u,v tendrían tres padres comunes, un core de orden siete. Así
\[
 |Y_3|+|Y_4|\le4\qquad (g=0,\ s=5).
\]
En el mismo caso \(s=5\), con cualquier g, si \(y\in Y_3\) ve a los dos centros tiene que ver algún padre de S. De lo contrario en \(J+y\) ambos serían vértices de grado siete con seis padres, contra P23. Dos vértices de \(Y_3\) que viesen cada uno a un solo centro tampoco son posibles, ya que compartirían tres padres y formarían un core junto con éstos y los dos centros.

## P42. Existencia de dos padres con vecinos comunes de grado seis

En ambas familias de P40 hay algún máximo Y de tamaño \(m-2\) en cuyo complemento J existen dos vértices de grado cinco con dos vecinos comunes adyacentes de grado seis.

Supongamos lo contrario. En todo J los padres de grado cinco son independientes y cada vértice de grado seis ve a lo sumo a uno de ellos. En efecto si v de grado seis viera dos padres, quitando uno se produciría una arista baja en un máximo de \(t_0\). El tercer vértice de su triángulo debe haber bajado de grado seis y ve también a ambos padres.

En todo máximo X de tamaño \(t_0\), cada \(x\in X_3\) ve a todos los activos F de \(H=V-X\). Si omitiera un activo v, vería a cada vecino suyo de F por P16. Al pasar a \(J=H+x\), cualquiera de estos vecinos sería de grado seis junto a los padres x,v. Así \(z=|F|\le5\). No hay \(K_4\) en F porque con x daría un core, y se tienen \(e_F\le7\) aristas. Con ocho o más, en cinco vértices o hay un \(K_4\), o el mínimo es al menos tres y F con x contiene un core.

Si \(g=0\) tomemos el diamante de P30. En el marco opuesto de P7 correspondiente a uno de sus triángulos, el cuarto vértice es exterior de grado tres y omite un miembro del triángulo, que es activo. Contradicción. En adelante \(g=1,\ h=0\).

### Un padre activador a lo sumo

En J sean P los padres, \(L_i\) los hijos de grado seis del padre i, L su unión, R el resto de grado seis, B los de grado siete y Z los de grado ocho. Al retirar i, las únicas aristas bajas posibles son entre sus hijos. El padre i se llama activador si hay alguna, en cuyo caso hay un triángulo \(K=\{a,b,c\}\) entre ellos.

Fijemos \(y\in Y_3\). Si omite a i, es de grado tres en \(Y+i\) y ve a todos los de K. Si ve a i, deberá ver al menos dos de K, como probamos ahora.

* Si no toca K, es de grado cuatro en \(Y+i\). Por P11 puede trasladarse en primer lugar al ala contraria. Como \(g=1\), el nuevo marco opuesto \(K+(Y+i-y)\) es mínimo. Sus cuatro vértices \(K+i\) son bajos y forman una clique. Esto se ha excluido.
* Si sólo ve a a de K, en \(J+y\) el triángulo \(T=\{i,b,c\}\) consta de vértices de grado seis. Al retirarlo queda mínimo cuatro. En efecto y es padre y sólo pierde a i. Los demás padres no ven a i,b,c. Un vértice de grado seis que perdiera los tres contactos sería otro hijo de i no visto por y y adyacente a b,c. Entonces y omitiría el triángulo formado por esos tres hijos y se aplicaría el caso anterior. Los grados superiores no pueden bajar de cuatro.

  El conjunto \(Y-y+T\) es, pues, 3-degenerado. Tiene tamaño m y valor q, por ser \(Y-y\) un máximo de tamaño \(t_0-2\) y T un triángulo de grado seis. Al eliminar un primer vértice w de grado tres se obtiene un máximo X de tamaño \(t_0\). Los miembros de T tienen grado cuatro, así que w está en \(Y-y\) y no toca T, pues \(Y-y\) tiene mínimo tres. En \(J+y-T\) tanto y como a quedaron de grado cuatro, luego ambos ven a w por el mínimo cinco de \(H=V-X\). Allí a,y,w forman un triángulo bajo. Todo miembro de \(X_3\) debe ver a a. Ninguno está en T, que conserva grado cuatro. Pero los dos únicos vecinos de a en Y son y y w. Imposible.

Por tanto y emplea al menos tres incidencias en cada bloque \(i+K\), y los bloques son disjuntos. Hay a lo sumo un padre activador.

### Las dos cotas incompatibles de tamaño

Sea \(M=N+1=a+4\), ahora con a en el sentido del cruce de P11. En cualquier J la cuenta de P30 con \(D=4\) da
\[
 6M\ge244-38+10|B|+40|Z|+2e(R).
\]
En detalle, seguimos pudiendo retirar dos padres cualesquiera y quedan las reglas de triangulación de P19. Por P30, los miembros de B tienen a lo sumo cinco padres y los aportes de B y Z al contar las aristas de L no incidentes con la única parte activa posible son al menos diez y cuarenta respectivamente en la cota inferior. La prueba de (10) se aplica porque una arista de hijos de padres distintos que no toque esa parte activa requiere un testigo de B. Las aristas de L incidentes con la parte activa de z hijos son a lo sumo \(5z-e_F\le19\), pues para \(z=5\) el mínimo dos y la triangulación de todas sus aristas obligan a \(e_F\ge6\), y para \(z=4\) bastan dos aristas. En ausencia de activación el coste es cero.

Por otra parte elegimos un marco mínimo con arista baja, que existe por P6. Usamos los índices efectivos de P25 en el ala mínima. Si hay \(\eta\) vértices de grado al menos siete en el prefijo, restamos \(\eta\) al número de bajos y lo sumamos al de altos para formar \(l,i\). El tamaño se conserva y \(\lambda_P\le l\). En la otra ala basta usar como v el número de bajos y como j el de altos, pues \(\lambda^{R}_{Q_0}\le v\). Si en P11 se traslada un vértice, los dos marcos son mínimos. Con los parámetros del cruce de P38 y d en el sentido de P11, se tienen \(2l+3\le3i+7,\ 2v+3+d\le3j+7,\ i+j\le8,\ d\le1\). Entonces \(a\le9+l+v+d\le25\), contra \(6M\ge206\).

Sin traslado, P25 y P32 dan
\[
 2l+3+\lceil (2l-4-i)_+/4\rceil\le3i+7,\qquad
 2v+3\le3j+24,\qquad i+j\le8 .
\]
Se usa aquí \(M\ge35\), luego \(n\ge37\). Para \(i=0,\ldots,8\) los máximos respectivos de l son
\(2,3,4,5,7,8,9,11,12\).
Por P16
\[
 a\le 9+l+v-\max(0,v+j-l-i-3,l+i-v-j-3).
\]
La expresión no decrece en l ni en v. Sustituyendo los máximos de l y \(v=\lfloor(3j+21)/2\rfloor\) y tomando el máximo sobre \(0\le j\le8-i\), se obtienen respectivamente \(16,19,22,24,28,30,31,30,24\). Así \(M\le35\).

Esto fuerza \(M=35,\ B=Z=\varnothing,\ e(R)\le2,\ |P|=4,\ |L|=20,\ |R|=11\). Tomemos los quince hijos de tres padres inactivos. No hay aristas entre ellos, pues una arista entre hijos de dos de estos padres exigiría un centro de B. El cuarto grupo de cinco hijos se denota por Q. Por la identidad de P30
\[
 e(L)=17+e(R),\qquad e(Q,R)=25-e(Q)-e(L).
\]
Como \(5z-e_F\ge17\), la parte activa de Q tiene cinco vértices (para cuatro el mínimo dos da a lo sumo dieciséis). Así \(e(Q)\ge6\) y \(e(Q,R)\le2-e(R)\). A lo sumo \(2e(R)+e(Q,R)\le4\) miembros de R ven a alguien de \(R+Q\).

Hay por tanto un miembro de R cuyos seis vecinos pertenecen a los quince hijos de padres inactivos. Tomemos dos de éstos, retiremos su padre o sus dos padres y luego uno de los dos hijos. Son pasos de grado cinco que preservan el mínimo cinco. Después de quitar los padres la capa baja es independiente, porque sólo incluye a los demás padres y los hijos de los padres retirados. Tras quitar el primer hijo, el miembro de R elegido y el otro hijo son bajos adyacentes. El triángulo exigido por P16 o P19 es imposible pues todos los vecinos del miembro de R están entre los quince independientes. Esto termina la prueba.

## P43. Tres padres y los marcos opuestos

Supongamos \(g=0\) y conservemos la notación de P41. Si \(s\ge3\), cada \(y\in Y_3\) ve a u o v. Bajo la misma hipótesis \(s\ge3\), existe además algún marco mínimo con arista baja en el que el exterior tiene al menos dos vértices de grado tres.

Para la primera afirmación sólo falta \(s=3\). En la excepción de P41 tendríamos \(S=\{i,j,k\}\) y los tres testigos independientes \(z_i,z_j,z_k\) en Y. En el marco mínimo \(H'=Y+i+j+u+v\) de P7, los vértices \(i,y,z_j\) forman un triángulo de grado cinco. En efecto y ve a i,j y omite a los centros, y \(z_j\) sólo ve a i entre los cuatro añadidos. Los vecinos de i en ese marco son \(u,v,y,z_j,z_k\), y los de y son \(i,j,z_j,z_i,z_k\). Fuera del triángulo el único vecino común de alguna pareja de él es \(z_k\), que ve a i e y, no a \(z_j\), y tiene grado seis. En efecto \(z_j\) omite a j,u,v y no ve a ninguno de los otros dos testigos. Al retirar el triángulo quedaría mínimo cuatro, imposible por P16.

Para la segunda afirmación, fijemos tres miembros I de S. Pongamos \(A=Y,\ B=J-I-u-v\). Ambos son máximos de tamaño \(m-2\). En efecto al retirar del J original a u,v y los tres de I se quitan \(2\cdot6+3\cdot5-7=20\) aristas. Como \(e(J)=3|J|-1-h\), queda \(e(B)=3|B|-6-h\), y se aplica P21. Cada miembro de I tiene tres contactos con cada ala y los dos centros tienen dos contactos con cada ala. Por tanto en el complemento de B tenemos igualmente a u,v como vecinos de grado seis con al menos los tres padres de I. La primera afirmación se aplica en ambas orientaciones.

Todo \(A+i\) y todo \(B+i\), para \(i\in I\), es exterior de un marco mínimo con triángulo bajo formado por los centros y otro de los tres padres. Si cada uno de esos seis exteriores tuviera un solo vértice de grado tres, éste sería i. Entonces todo miembro de \(A_3\) y todo miembro de \(B_3\) vería a los tres de I. Tomemos uno de cada grupo, que existe por P21. Ambos ven también algún centro. Con I y los dos centros forman un core de orden siete. Contradicción.

### Restricciones adicionales si el grado tres exterior es siempre único

En esa subclase, P42 da algún par con dos padres y éstos nunca pueden ser tres por lo anterior. En todo marco mínimo H con arista baja, en cada triángulo bajo K puede haber a lo sumo un cuarto bajo adyacente a dos de K. No puede ser adyacente a los tres por P22. Cada uno que ve dos pasa a grado tres en el exterior del marco opuesto, donde hemos supuesto unicidad.

Si no hay tal cuarto bajo, existe un vértice de grado seis en H vecino de todo K, por la existencia de un grado tres en \(H-K\). Por ello dos de estos triángulos sin cuarto bajo no pueden tener un vértice común. En otro caso el vértice común tendría cuatro vecinos en la unión de los triángulos y un único vecino adicional que debería ver a ambos triángulos. Esos seis vértices tendrían cinco grados cinco y un grado seis en H y al menos once aristas internas. Al retirarlos quedarían al menos
\[
 3|H|-3-h -31 + 11 =3(|H|-6)-5-h
\]
aristas, contra el máximo en \(|H|-6=m-4\) de P21.

## P44. Cliques bajas de cuatro en orden par

Sea \(g=1\), con \(n=2m,\ h=0,\ m\ge14\). Sea H el complemento de un máximo de tamaño \(m-1\). Si hay una clique W de cuatro vértices en \(H_5\), entonces \(A=H-W\) es saturado en el sentido de P31 y tiene orden \(a=m-3\). En efecto \(e(H)=3|H|-4\) y quitar W resta catorce aristas. La 3-degeneración también resulta de P16. En \(J=V-A\) la clique W es de grado seis, con dos vecinos en A por vértice.

Recíprocamente, para cualquier máximo A de tamaño \(m-3\), toda clique W de cuatro en \(J_6\) da un marco mínimo \(A+W\) del tipo anterior. En efecto \(e(J)=3|J|\). Al quitar W se pierden dieciocho aristas y queda un máximo de tamaño \(m-1\). El complemento tiene mínimo cinco y W es una clique de bajos. Por tanto
\[
 2|A_3|+|A_4|\le8.
\]
Cada uno de los de grado tres tiene que ver al menos dos vértices de cada clique de este tipo y cada uno de los de grado cuatro al menos uno.

En \(J-W\), los vértices de grado tres son precisamente los de grado seis en J que ven un triángulo de W. En efecto los grados tres del exterior deben cubrir todas las aristas de W y no pueden verlo entero por la prohibición de \(K_5\). En particular siempre existe otra clique del mismo tipo que comparte un triángulo con W.

### Extensiones en la capa de grado seis

A partir de W añadamos vértices de \(J_6\) con tres vecinos en el conjunto ya construido. Si R es el conjunto obtenido y quedan al menos tres vértices en \(J-R\), se tiene
\[
 e(R)=3|R|-6,\qquad e(R,J-R)=12,\qquad
 e(J-R)=3|J-R|-6 .
\]
Además \(J-R\) es 3-degenerado porque lo era \(J-W\). Si se para sin poder continuar y quedan al menos cuatro, los vértices de grado tres en el resto sólo pueden tener grados cinco, siete u ocho en J.

En particular, si J es 6-regular y contiene W se consigue una ordenación con **todos los segmentos iniciales y finales de tamaño entre tres y m saturados**. Basta continuar hasta que queden tres vértices, ordenando arbitrariamente los tres finales y los cuatro primeros. Las igualdades valen también en los segmentos extremos y cada segmento final de longitud m se construye en el orden inverso porque cada vértice interior desde la cuarta posición hasta la de índice m, ambas inclusive tiene tres vecinos anteriores y tres posteriores.

### Cotas si J es 6-regular

En esa subclase \(a\le17\), y si a es par \(a\le16\). Para verlo tomemos en A un segmento inicial P de construcción de tamaño \(p=\lceil a/2\rceil\) y dividamos J en dos segmentos de la ordenación anterior de tamaños tan iguales como sea posible. Al unir P a uno de ellos, la cota de P1 para orden m permite como máximo seis aristas de enlace. Con el otro segmento permite seis si a es par, u ocho si a es impar porque el tamaño es \(m+1\) y \(f(m+1)=3(m+1)-6+2\) en orden par. Hay \(2a+12\) incidencias entre A y J. Si \(a=2k\) se requieren por tanto al menos \(4k\) incidencias salientes de \(A-P\), y si \(a=2k+1\) se requieren al menos \(2a-2=4k\). Pero \(A-P\) tiene k vértices y envía a lo sumo \(3k+2|A_3|+|A_4|\le3k+8\). Así \(k\le8\). En particular \(n\le40\) en esta subclase.

Hay un requisito más fuerte sobre los contactos individuales. Para \(P\subset A\) cualquiera de tamaño \(1\le p\le\lfloor a/2\rfloor\), sean \(R,T\) los segmentos inicial y final de J de tamaño \(m-p\) cada uno. Entonces
\[
 e(P)+e(P,R)\le3p,\qquad e(P)+e(P,T)\le3p.
\]
Se usa P1 en tamaño m. Como \(R+T\) entendido como unión cubre J y ambos segmentos se solapan en las \(a-2p\) posiciones centrales \(I_p\), sumando y usando la regularidad obtenemos
\[
 e(P,A-P)\ \ge\ 2p+e(P,I_p).
\]
Esto exige en particular \(\beta(A)\ge2\lfloor a/2\rfloor\). Las desigualdades individuales con el segmento inicial o final siguen valiendo para todo \(1\le p\le a\), aunque al dejar de solaparse ya no se usa la última deducción. No se afirma la imposibilidad de estas desigualdades.

## P45. Rueda en orden impar y catorce óptimos

Se incorpora aquí la demostración E52.1–E52.6 del anexo [ESTRUCTURA52.md](ESTRUCTURA52.md), con la exclusión de vw por P22 corregida en el apartado «Ámbito». Para \(g=0\) sea A un máximo de orden \(m-2\). Supongamos que en su complemento los dos padres i,j ven a tres vértices u,v,w de grado seis con aristas uv,uw. El módulo W es una rueda y el otro lado B es de nuevo un máximo del mismo orden. Cada vértice de \(A_3\) que ve a i,j ve a uno de u,v,w.

Bajo la **hipótesis adicional U** de P43, todo grado tres de A ve a i,j,u y todo grado cuatro ve al menos dos de cada uno de los dos cuartetos formados por i,j,u y una de las otras dos puntas. Se admite que vea v,w y sólo a uno de i,j,u. Así \(1\le |A_3|\le2,\ |A_3|+|A_4|\le4\), y simétricamente para B intercambiando las parejas i,j y v,w. En los cuatro marcos mínimos que se obtienen añadiendo estos cuartetos al ala correspondiente, sólo están activos los cuatro bajos del diamante. Los siete cores de cada orientación de E52.6 forman una familia cerrada por P3 y P7. No se afirma que sean todos los óptimos ni que U sea necesaria.

El argumento de salto de E52.3 no depende de U. Si \(h(t)=0,\ h(t+1)=1,\ t+1\le m\), para un máximo T de tamaño t no hay \(F\subseteq V-T\) de tamaño a lo sumo \(t+1\) con \(e(F)\ge3|F|-6\) que deje \(V-(T\cup F)\) 3-degenerado. En efecto el grado mínimo en \(V-T\) es al menos seis, de modo que pelar el resto permite ampliar F con tres o más aristas en cada paso hasta \(t+1\).


## P46. Ciclos en el último tamaño saturado

Sea \(g=0,\ h=1\). Sea t el último tamaño hasta m con \(h(t)=0\), T cualquier máximo de ese tamaño, \(a=m-t\ge5\) por P21, \(J=V-T,\ F=J_6,\ Y=J_7,\ Z=J_8\). Se tiene \(\delta(J)\ge6\) por P1. Definamos
\[
 w(x)=d_J(x)-5,\quad \psi(S)=e(S)-\sum_{x\in S}w(x).
\]
Cada x de J tiene \(3-w(x)\) vecinos en T. Para \(S\subseteq J\),
\[
 e(T+S)=3|T+S|-6+\psi(S).
\]
Si \(1\le |S|\le a\), entonces \(\psi(S)\le-1\). Si S no es vacío y \(\psi(S)\ge0\), el conjunto \(T+S\) contiene un core por P15, luego \(J-S\) es 3-degenerado.

Si \(|S|=a+1\), P1 da \(\psi(S)\le0\). En la igualdad \(T+S\) es máximo de orden \(m+1\) y tiene mínimo cuatro. Si además hay algún ajustado, quitarlo deja un máximo de orden m, 3-degenerado por P1. Por tanto el corte es óptimo de P3 con core de orden c. En particular todo vértice de grado tres del complemento ve a **todos** los ajustados por P3. Existe tal vértice por la 3-degeneración del complemento y su maximalidad de aristas en orden m.

Para cualquier ciclo de F tenemos \(\psi\ge0\). En uno de longitud mínima l se cumple
\[
 l\ge\left\lceil5(a-1)/3\right\rceil,\qquad
 l\ge 2(a-1)\quad\text{si } Z=\varnothing .
\]
En efecto \(l\ge a+1\ge6\) y el primer vértice y de la eliminación del resto de J debe ver al menos \(w(y)+2\) vértices del ciclo. No puede pertenecer a F, pues tres contactos darían un ciclo más corto. Escojamos \(w(y)+2\) de esos contactos. Cada arco entre \(w(y)+1\) consecutivos de los escogidos, contando ambos extremos, consta de al menos \(a-1\) aristas. De tener menos, el camino junto con y tendría tamaño a lo sumo a y exceso no negativo. Sumando las longitudes se obtiene \(w(y)l\ge(w(y)+2)(a-1)\).

### Cuando \(t=m-5\)

Ahora \(e(J)=3|J|+5,\ |Y|+2|Z|=10\). En un conjunto Q de siete vértices con \(\psi(Q)=2\), el lado \(T+Q\) es complemento de un máximo de \(m-1\) por P1. Tiene mínimo cinco y toda arista de su capa de grado cinco se triangula en ella. Si un bajo x de Q tiene b aristas hacia otros bajos de Q que no están en ningún triángulo bajo enteramente en Q, entonces
\[
 b\le 3-w(x).
\]
En efecto cada arista necesita un testigo bajo en T y cada testigo toca como máximo a dos de Q, pues \(\delta(T)\ge3\).

Dos miembros y,z de Y tienen a lo sumo tres vecinos comunes en F, y a lo sumo dos si son adyacentes. El caso adyacente con tres daría exceso no negativo en cinco vértices. Si ven los mismos cuatro en F, éstos son independientes por la cota \(\psi\le0\) para seis. Forman con y,z un conjunto S de seis con \(\psi=0\). En \(T+S\) los cuatro son ajustados, luego un vértice u de grado tres en el complemento los ve a todos. Ve a lo sumo uno de y,z. Se tiene \(\psi(S+u)=2\), y el centro de Y omitido por u es bajo en \(T+S+u\), al igual que los cuatro ajustados. Sus cuatro aristas carecen de triángulo bajo en \(S+u\), contra la cota anterior.


## P47. Sin grados ocho, la capa seis se descompone en árboles pequeños

Conservemos \(t=m-5,\ g=0,\ h=1\) y supongamos \(Z=\varnothing\). Entonces F es un bosque de componentes de orden a lo sumo cuatro. En particular \(9\le f=|F|=m-4\le15\) y \(n\le39\).

### Árboles con tres contactos

Cada \(y\in Y\) ve a lo sumo dos vértices de cualquier árbol en F de orden a lo sumo cinco. Hasta cuatro se deduce de \(\psi\le-1\) en cinco. En cinco, si y tiene tres o más contactos, el árbol con y da un conjunto S de seis con \(\psi\ge0\), luego \(\psi=0\) y hay tres contactos. Cada vértice de S tiene \(d_S(i)-w(i)\ge1\) pues cualquier subconjunto de cinco tiene exceso negativo. La suma de esas diferencias es siete, por lo que cinco de los seis son ajustados en \(T+S\). Por P46 el primer vértice de grado tres del complemento vería a los cinco, y tendría grado al menos ocho en J, imposible. Como en P46 las cuatro incidencias necesarias sobre el ciclo más corto han de tener cada terna consecutiva extendida por al menos cinco aristas. La cintura de F es por tanto al menos diez.

Afirmamos que la misma cota de dos contactos se cumple para un árbol R de orden seis en F. De lo contrario algún y de Y ve exactamente tres de R, incluyendo todas sus hojas, como se ve suprimiendo una hoja cualquiera u. El conjunto \(T+(R-u)\) es máximo de tamaño m. En su complemento hay mínimo cinco pues ningún otro miembro de F ve a dos del árbol restante y ningún miembro de Y ve a tres. La arista uy es baja, por tanto hay un tercer bajo z vecino de ambos. En efecto añadir los extremos al máximo de orden m viola la cota de P15 para un 3-degenerado, y sin el tercer bajo quedaría mínimo cuatro en el resto. El vértice z no pertenece a F, pues ve a u y al menos a un vértice de \(R-u\) y la cintura es al menos diez. Así z pertenece a Y y ve a tres vértices de R, incluidas todas las hojas. Por P46 no hay tres hojas, pues y,z son adyacentes. Por tanto R es un camino \(x_0,\ldots,x_5\), y los contactos interiores de y y z son distintos.

Consideremos \(C=T+R+y+z\). El exceso de los ocho añadidos es dos, luego \(p(C)=m+7=q\). Es 4-degenerado. Se puede quitar primero cualquiera de los dos interiores que omiten y,z, con grado cuatro. Después se quitan vecinos sucesivos a lo largo del camino en ambos sentidos, pues cada vértice del camino tenía grado a lo sumo cinco en C. Quedan y,z y T, que se pelan. Su complemento es 3-degenerado por P46. Así es un óptimo de orden \(m+3\).

Por P5 en un óptimo de orden mayor que \(c=m+1\) los ajustados son independientes. Además quitar uno deja todavía un core si el orden inicial era mayor que c, pues el lado opuesto queda de orden menor que c. Por ello los dos interiores ajustados del camino no están a distancia uno ni dos, ya que en distancia dos al quitar uno surgiría una arista ajustada en un óptimo de orden \(m+2\). Han de ser \(x_1,x_4\). Al quitar ambos queda un óptimo de orden c, con cuatro ajustados \(x_0,x_2,x_3,x_5\). El primer grado tres u del complemento debe ver a esos cuatro y por tanto no ve a y ni z. Al añadirlo se tiene el marco de mínimo cinco de P46, con u y esos cuatro bajos. Las aristas de u a \(x_0,x_5\) no tienen triángulo entre los siete añadidos porque ambos extremos del camino sólo ven a y,z,u en la parte añadida. Pero \(d_J(u)=7\), contra la cota para b de P46. Esto prueba la afirmación.

### Órdenes de las componentes

Por P40, \(13\le m\le28\), luego \(9\le f=m-4\le24\). Sea \(b=e(Y)\). Se tiene \(e(F)=3f-35+b\), luego el grado medio de F es al menos \(6-70/f\). Si \(f\ge20\) esta cantidad es al menos \(5/2\), y la cota de Moore de cintura diez da
\[
 f\ \ge\ 2\sum_{i=0}^4(3/2)^i>24.
\]
Como en P21, se pela hasta mínimo dos sin bajar la media y se cuentan los árboles de recorridos sin retroceso desde una arista orientada, ahora a profundidad cuatro en ambos sentidos, por P8. Luego \(f\le19\).

Todo conjunto conexo de seis vértices en F es un árbol y envía al menos seis aristas al resto de F. De hecho envía \(36-10=26\) al resto de J y como máximo veinte a Y. Supongamos que F tiene un ciclo mínimo de longitud l. Para cada arco de seis vértices consecutivos, al menos cuatro aristas salen del ciclo. Sumando, si k cuenta las aristas que salen del ciclo, \(6k\ge4l\). Sus extremos externos son distintos. Por tanto \(f\ge l+\lceil 2l/3\rceil\ge17\). Sea B ese conjunto de k vecinos. Es independiente y cada vértice restante ve a lo sumo uno de B, pues dos producirían un ciclo de longitud a lo sumo \(\lfloor l/2\rfloor+4<l\). Quedan \(r=f-l-k\le2\) vértices, así
\[
 3f-35\le e(F)\le l+k+r+\binom r2\le f+1.
\]
Para \(f=19\) es imposible y para \(f=18\) se tiene \(r\le1\), también imposible. Si \(f=17\), se tiene \(l=10,k=7,r=0\). Hay un arco de seis con exactamente cuatro aristas salientes del ciclo, por el promedio 4,2 y la cota inferior cuatro. Tomemos cinco consecutivos en ese arco que conserven al menos una salida. Esos cinco junto con uno de sus vecinos externos envían como máximo cinco aristas a F, contradicción.

Así F es un bosque. Si una componente tuviera al menos seis vértices, tendría entre doce y diecinueve. Ninguna arista podría dejar ambas partes de orden al menos seis, pues en la parte menor, de orden a lo sumo nueve, se podrían tomar seis conectados con a lo sumo cuatro aristas de salida. Orientando las aristas hacia la parte de orden mayor se obtiene un sumidero con d ramas de órdenes \(s_i\le5\), \(1\le d\le6\), \(11\le\sum s_i\le18\). Existe una selección de j ramas con suma L tal que \(5\le L\le 10-d+j\). Esta comprobación finita se reproduce con

```python
from itertools import combinations as sets, combinations_with_replacement as multisets
for d in range(1,7):
    for sizes in multisets(range(1,6), d):
        if 11 <= sum(sizes) <= 18:
            assert any(5 <= sum(I) <= 10-d+j
                       for j in range(1,d+1) for I in sets(sizes,j))
```

Tomando el centro y cinco vértices de esas ramas de manera conexa quedan como máximo \(d-j+L-5\le5\) aristas salientes. Tampoco existe una componente de orden cinco, que enviaría veintidós aristas a Y. Finalmente \(3f-35\le e(F)\le3f/4\) da \(f\le15\).


## P48. Activadores en la rueda

Se incorpora aquí la demostración [VARIACION57.md](VARIACION57.md), V57.1–V57.5, auditada en A35. En \(g=0\) bajo U y en la rueda de P45, los catorce óptimos siguen siendo una familia cerrada entre los de su tamaño incluso permitiendo excursiones de movimientos unitarios a valor q. En \(J=A+W\), sólo los dos padres v,w activan aristas bajas al retirarlos. El recuento en V57.4 da
\[
 6(m+3)\ge61(2+2h)-56.
\]
Como \(m\le28\) si \(h=1\), en esta subclase necesariamente \(h=0\). En ese caso rigen además las restricciones de V57.5 a los cruces de prefijos. No se afirma que la rueda sea necesaria ni que U valga en general.

## P49. Pares con tres vecinos comunes en el bosque de P47

En la situación de P47, sean y,z de Y con tres vecinos comunes en F. Éstos forman una terna independiente I, los centros no son adyacentes y \(S=I+y+z\) tiene \(\psi=-1\), por P46. Todo \(x\in F-I\) tiene como mucho un vecino en S. Ningún tercer vértice de Y ve a toda I.

En efecto, un x como el primero que viole la tesis tiene exactamente dos vecinos en S por P46. No son y,z por la prohibición de cuatro comunes. En \(T+S+x\) hay cuatro ajustados entre los seis añadidos, a saber x y los tres de S que omite. Un vértice u de grado tres en el exterior debe verlos a los cuatro, así que es de Y y no ve a ninguno de los otros dos. En \(H=T+S+x+u\) los siete añadidos son bajos y rige la cota para b de P46.

* Si x ve a dos de I, sus tres aristas bajas entre los siete carecen de triángulo entre ellos. Pero x tiene sólo dos contactos con T.
* Si x ve a y y un miembro de I, las aristas de y hacia los otros dos miembros de I carecen de tal triángulo. Ahora y sólo tiene un contacto con T.

Por último, si \(x\in Y-\{y,z\}\) ve a los tres de I, ya se tiene \(\psi(S+x)=0\) sin contar aristas de x a los centros, luego no hay tales aristas. Son ajustados los tres centros en \(T+S+x\). El vértice u de grado tres externo los ve a los tres y a lo sumo a uno de I. Los tres centros y los miembros de I omitidos por u son bajos en \(H=T+S+x+u\). Las aristas de cada centro a esos al menos dos miembros de I necesitan de nuevo más de un testigo en T, imposible.


## P50. Dos componentes con dos contactos

En P47, si un mismo \(y\in Y\) ve dos vértices en una componente de F y otros dos en otra, sean P,Q los caminos respectivos entre ellos, incluidos los extremos. Se cumple
\[
 |P|+|Q|\ge7.
\]

Sea \(r=|P|+|Q|\). En \(S=P+Q+y\) se tiene \(\psi=0\). Por P46, \(r\ge5\). En igualdad los cinco de F serían ajustados en \(T+S\) y un grado tres exterior tendría grado al menos ocho en J. Queda excluir \(r=6\).

El primer vértice z que se pela en \(J-S\) no es de F, pues los de F exteriores ven como máximo a un vértice de \(P+Q\) y a y. Así \(z\in Y\) y ve al menos cuatro de S. Se tiene \(\psi(S+z)\ge2\) y \(C=T+S+z\) contiene un core con \(p(C)\le q\). Es también 4-degenerado. En efecto z omite al menos dos de los seis de F, que tienen grado cuatro en C. Quitando uno se pela su camino en ambos sentidos como en P47. Ahora y,z tienen grado a lo sumo cuatro, y sin ellos se acaba de pelar. Por P3 hay igualdad \(p(C)=q\), luego z ve exactamente cuatro de S.

Como en P47 los vértices omitidos por z en un mismo camino están a distancia al menos tres. Si ambos caminos tienen tres vértices, z ha de ver a dos de cada uno. No ve a y. Tampoco puede ver los dos extremos de un camino y al menos uno del otro, pues con tres comunes se contradiría P49 al considerar el vecino del extremo común en el otro camino, que también ve a z. Por tanto z ve en cada camino a un extremo y al punto medio. Suprimiendo los dos extremos ajustados queda todavía un core óptimo de tamaño c por P5. Pero y conserva sólo su vecino en T y los dos extremos que ve z. Imposible.

Supongamos ahora que P tiene dos vértices y Q es el camino \(v_1v_2v_3v_4\). Si z ve ambos vértices de P, no puede ver ningún extremo de Q por P49, pues los dos comunes en P son adyacentes. Si además ve dos en Q, serían los interiores y se obtendría el caso \(r=4\) para z. Si ve sólo uno en Q, allí omitiría tres vértices, imposible. Por tanto z sólo ve uno en P. Ha de ver a y y a los dos interiores de Q, pues omite dos de Q, necesariamente los extremos.

En el máximo \(T+Q\) de tamaño \(m-1\), el complemento tiene a y,z como bajos adyacentes. Su triángulo requiere un tercer bajo u, de Y pues Q es una componente entera de F. Los dos extremos del camino tienen grado tres en \(T+Q\), luego cubren ese triángulo por P16. Como omiten a z, ven a u. Pasando el triángulo al otro lado por P7 resulta el marco mínimo \(H=T+Q+y+z+u\), con los siete añadidos bajos. En él las aristas \(v_1v_2\) y \(v_3v_4\) requieren testigos bajos en T, necesariamente distintos porque cada uno ve a lo sumo dos de los siete. Así la capa baja contiene tres triángulos disjuntos, los dos obtenidos y el de y,z,u. El primer grado tres exterior necesitaría cubrirlos con cinco vecinos, imposible. Esto prueba la cota.


## P51. En el salto \(t=m-5\) es necesario el grado ocho en J

**Alcance.** Bajo \(g=0,\ h=1,\ h(m-5)=0\), para **todo** máximo de orden \(m-5\) el complemento J tiene al menos un vértice de grado ocho. La comprobación finita de este apartado sólo trata configuraciones del complemento, sin generar T ni el grafo original.

Supongamos que \(Z=\varnothing\). Por P47, F es un bosque de \(f\in[9,15]\) vértices cuyas componentes son caminos de uno a cuatro vértices o estrellas de tres hojas. El otro conjunto Y tiene diez vértices. Sean k el número de componentes y b el de aristas internas de Y. Se tiene \(b=35-2f-k\) y no hace falta tratar valores negativos. Para cada \(x\in F\) la fila de la matriz de incidencia con Y tiene suma \(r_x=6-d_F(x)\). Para \(y\in Y\) sea \(M_y=N_F(y)\).

El verificador [pruebas/forest58.cpp](pruebas/forest58.cpp) genera las listas no ordenadas de componentes con repetición. Para cada una usa las siguientes condiciones necesarias.

1. Cada columna \(M_y\) tiene tamaño \(r\in[7-b,7]\), con a lo sumo dos incidencias por componente. Para todo par de componentes con dos contactos se comprueba P50. Además
\[
  \sum_{x\in M_y}(r_x-1)=\sum_{z\in Y-y}|M_y\cap M_z|\le 27-(7-r)=20+r
\]
por P46 aplicada a los nueve pares. La tabla top de prefijos se calcula tomando el máximo entre las dos posibilidades del siguiente bit, con −1 para ausencia de posibilidad. Debe ser posible alcanzar la suma total \(70-2b\).
2. Las filas se añaden con todas las elecciones de su suma prescrita. Se exige P49 junto con P46 al formarse las tres incidencias comunes de dos columnas. Se descartan un cuarto vecino común, una arista de uno de los comunes hacia el resto de la unión de ambas columnas, un vecino en F común a dos de la terna y una tercera columna que contenga la terna entera. Todo descarte es persistente al completar la matriz.
3. Basta conservar una matriz lexicográficamente máxima en el orden de lectura por filas dentro de cada órbita de permutaciones de Y y automorfismos del bosque. Así las columnas con prefijo igual deben tener los unos antes que los ceros en la siguiente fila. Los extremos de cada camino y las hojas de cada estrella se ordenan por su fila, permitiendo igualdad. En un camino de cuatro la inversión intercambia también los dos interiores, que se consideran después de los extremos. Entre componentes iguales se comparan los bloques completos por el primer desacuerdo. No se requiere unicidad de la forma así obtenida.
4. Si se propone una arista yz de Y, P46 obliga a que los subconjuntos de dos vértices de Y y dos o tres de F formados con ella tengan a lo sumo cinco o seis aristas respectivamente. En la función edgeAllowed, para dos comunes no puede haber arista entre ellos, otra incidencia interna desde ellos a la unión de ambas columnas ni un tercer vértice de F adyacente a ambos. Un camino de tres de F con el centro o un extremo común y los demás en la unión también queda prohibido. Esto permite acotar los posibles grados de Y antes de terminar la matriz.
5. Se completan las aristas de Y por vértice eligiendo todos los subconjuntos de vecinos posteriores permitidos que completan su grado. Una terna de Y con al menos dos aristas no puede tener dos contactos comunes en F. Si forma triángulo, un vecino común en F y otro vecino de dos de la terna también darían al menos ocho aristas en cinco vértices de peso ocho. Ambas podas aplican P46.
6. En cada matriz completada con Y se recorren los conjuntos S de siete vértices de J hasta encontrar uno con \(\psi(S)\ge0\) para el que, al pelar todos los vértices de grado a lo sumo tres en \(J-S\), queda un conjunto no vacío. Esto contradice P46 y descarta la configuración. Si no se encuentra, la rutina devuelve el candidato y termina con código de salida 1. Para la validez de un descarte basta un solo S. No se usa un límite de tiempo ni de nodos.

La reproducción con C++20 da 395 listas de componentes, 3 101 494 nodos de la recursión de filas, 252 matrices que llegan al paso 5 y 65 853 completadas que pasan al paso 6, sin supervivientes. Registro en [datos/forest58.log](datos/forest58.log). No se usa ninguno de los ensayos exploratorios de la serie rows58.


## P52. Alguna arista entre vértices de grados siete y ocho

En el caso de P46, si \(Y+Z\) es independiente entonces F es un bosque y cada \(y\in Y+Z\) tiene a lo sumo \(w(y)\) contactos en cada componente de F.

En efecto si hay ciclo mínimo de longitud l, por P46 se tiene \(l\ge7\), y al elegir el arco más corto entre los del argumento de P46 se obtiene un árbol R de F con \(r\le\lfloor3l/5\rfloor+1\le l-2\) vértices y con un vértice alto que ve más que su peso en R. Escojamos un árbol R mínimo por su tamaño con esta última propiedad. Se hace lo mismo directamente en ausencia de ciclos si falla la conclusión sobre los contactos. Un alto y que supera su peso en R ve exactamente \(w(y)+1\) de R incluidas todas las hojas. Al retirar de J el árbol menos una hoja u queda mínimo cinco por minimalidad y por la cota de cintura. La arista uy es baja y requiere un tercer bajo, porque \(\psi(R+y)=0\) deja complemento 3-degenerado. Ese tercer bajo no puede pertenecer a F, pues uniría a u con el resto de R y cerraría un ciclo de longitud a lo sumo \(r+1\). Esto contradice la independencia de los altos.

Ahora si \(t=m-5\), **siempre hay una arista en \(Y+Z\)**. Supongamos lo contrario. Pongamos \(z=|Z|,\ f=m-4+z\). Por P51, \(z\ge1\). Cada componente de F de orden s envía \(4s+2\) aristas a los altos, como máximo \(2(10-2z)+3z=20-z\). De \(e(F)=3f-35+3z\) y \(f\ge9+z\) se deduce \(z\le2\), pues para \(z\ge3\) se tendría \(3f-35+3z\le2f/3\), imposible. Para z uno o dos, el tamaño de las componentes es a lo sumo cuatro. Usando \(e(F)\le3f/4\) queda \(f\le14\) o \(f\le12\), respectivamente.

Si \(z=2\), las 42 incidencias de los seis miembros de Y en F producen al menos \(6\binom32+6\binom42=54\) pares contados por vecino común en F, por convexidad con hasta doce receptores. P46 permite sólo \(3\binom62=45\). Para \(z=1\), las 56 incidencias en hasta catorce vértices exigen al menos \(14\binom42=84\) pares, justo el máximo permitido. Por tanto \(f=14\), cada vértice de F ve a cuatro de Y y cada par de Y tiene tres comunes I en F.

Para cada tal par y,z' y su terna I, todo \(x\in F-I\) ve a lo sumo uno de los cinco. En efecto si viese a dos, como en P49 habría cuatro ajustados entre los seis añadidos, uno de ellos un alto pues x no ve a los dos centros. El primer grado tres de fuera estaría por tanto en \(Y+Z\) y vería a un alto, imposible. Además la terna I es independiente por P46. Así dos vecinos en F no pueden ver al mismo y de Y. De lo contrario el primero y cualquier otro de sus contactos con Y darían la terna común que prohíbe esa adyacencia. Los conjuntos de cuatro contactos con Y de dos vecinos en F son entonces complementarios. Dos a distancia dos tendrían idénticos contactos, contradiciendo la misma restricción al considerar su vecino intermedio. Pero \(e(F)=10>14/2\), lo que termina la prueba.


## P53. Un conjunto mínimo de exceso no negativo en el salto

Adoptamos las hipótesis de P46 con \(t=m-5\), sin restricciones sobre los grados altos. Se tiene \(N=|J|=m+6\ge19,\ e(J)=3N+5\). Sea r el tamaño mínimo de un conjunto no vacío S de J tal que \(\psi(S)\ge0\), y q' el máximo exceso en tamaño r. Estos parámetros sólo se usan localmente en P53–P54.

### Dos cotas para subconjuntos que dejan un resto 3-degenerado

Se cumple
\[
 6\le r\le\lfloor N/2\rfloor.
\]
En efecto, para \(s=\lfloor N/2\rfloor,\ l=N-s\), si \(r>s\), la identidad
\[
 \psi(S)=5|S|-e(J)+e(J-S)
\]
daría \(e(J-S)\le3l+4-2s\) para todo S de tamaño s. Pero el promedio de \(e(J-S)\) es \((3N+5)l(l-1)/(N(N-1))\), estrictamente mayor para \(N\ge19\). Para \(N=2s\) la diferencia tras multiplicar por \(2(2s-1)\) es \(2s^2-15s+3\), y para \(N=2s+1\) tras multiplicar por \(2s+1\) es \(s^2-8s-3\).

Si P es un subconjunto no vacío de J tal que \(J-P\) es 3-degenerado, al alargar P por un orden de eliminación del resto se añaden al menos tres aristas por paso, por el mínimo seis de J. Obtenemos
\[
 \begin{array}{ll}
 e(P)\le3|P|-7 & (|P|\le m),\\
 e(P)\le3|P|+6-2r & (|P|\le N-r+1).
 \end{array} \tag{15}
\]
La primera desigualdad usa P45 hasta \(t+1\) y P1 entre \(t+1\) y m. La segunda aplica la identidad anterior al resto de orden \(r-1\) al final de la ampliación. En particular ambas se aplican si \(\psi(P)\ge0\), con los tamaños indicados.

### Perfil del exceso

Sea \(B_j=\max_{|S|=j}\psi(S)\) en J. Para \(r\le j<N\) se tiene \(B_{j+1}\ge B_j+2\). Basta añadir el primer vértice z de la eliminación de \(J-S\) para un S máximo, que ve al menos \(w(z)+2\) en S. Además, por P1 y simetría,
\[
 B_j\le2(j-6)+[j>10]\quad(6\le j\le13).
\]
En efecto \(n-t-j=m+6-j\ge6\) y su déficit vale uno para \(6\le j\le10\).
En un máximo S de tamaño j cada vértice tiene \(d_S(i)-w(i)\ge B_j-B_{j-1}\), luego
\[
 e(S)+B_j\ge j(B_j-B_{j-1}). \tag{16}
\]
Como \(B_{r-1}\le-1\), en tamaño r las ecuaciones (15) y (16) dan \((r-1)q'\le6\). Si \(r=6\), P1 da \(q'=0\). Si \(r=7\) cabe 0 o 1. Para \(r\ge8\) queda \(q'=0\).

Cuando \(q'=0\), al pasar a \(j=r+1\) tenemos
\[
 2r\le r B_{r+1}\le e(S)\le r+9
\]
para un máximo S de ese tamaño, por (15), (16) y \(2r\le N\). Así \(r\le9\) y \(B_{r+1}=2\). En general si \(q'=0,\ 1\le i\le r-4,\ r+i\le N-r+1\), se tiene \(B_{r+i}=2i\). En efecto un primer fallo daría por (16)
\[
 e(S)\ge (r+i-1)(2i+1)-2(i-1)(r+i)=3r+i-1,
\]
mayor que \(r+3i+6\) por (15).

### Los dos casos de mayor r

Supongamos \(r=8\) o 9. Sea Q máximo en tamaño \(r+1\), con exceso dos. Cada vértice tiene \(d_Q\ge w+2\). Si un vértice v de Q tiene igualdad lo llamaremos bajo en Q. El primer z de una eliminación de \(J-Q\) ve exactamente \(w(z)+2\) en Q, ya que \(B_{r+2}=4\). Sus contactos cubren todas las aristas entre bajos. En efecto quitar dos bajos adyacentes de \(Q+z\) omitidos por z perdería tres en el exceso y dejaría exceso uno en tamaño r.

Si \(r=9\), \(e(Q)=18\) y todos son bajos. Por (15) para \(Q+z\), z tiene sólo tres vecinos en Q. Los siete omitidos son independientes de grado al menos tres en Q, lo que requeriría al menos veintiuna aristas. Imposible.

Si \(r=8\), tenemos las dos alternativas siguientes.

* Para \(e(Q)=16\) todos son bajos. Los contactos de z son cuatro, por (15) y porque con tres los seis omitidos exigirían dieciocho aristas.
* Para \(e(Q)=17\) hay un único no bajo, con \(d_Q=w+3\). Ahora z tiene tres contactos en Q y el no bajo debe ser uno de los seis omitidos, de nuevo porque dieciocho aristas son demasiadas.

Así en los dos casos Q consiste en un conjunto de cuatro, formado por los vecinos de z y el posible no bajo, y un conjunto independiente de cinco, cada uno de los cuales ve a tres o cuatro del primero. Esta clasificación se usa en P54.


## P54. El quinto nivel tampoco permite un salto

Se tiene \(h(m-5)=h\) en todos los casos restantes de P40. Sólo falta tratar \(h=1,\ g=0,\ h(m-5)=0\), para el que valen P46 y P53. La demostración que sigue no usa P47 ni P49–P52.

### Regla de continuación

Para toda configuración ya determinada sobre \(P\subset J\), con \(\psi(P)\ge0\), se conocen el subgrafo inducido y el peso de cada vértice, entre uno y tres. Mientras queden vértices por determinar, elíjase un conjunto no vacío \(R\subseteq P\), con \(\psi(R)\ge0\), para el que no hay aún \(x\in P-R\) con \(d_R(x)\ge w(x)+2\). Se puede tomar el propio P. El verificador prefiere un conjunto de tamaño mínimo.

Por P46, \(J-R\) es 3-degenerado. Su primer vértice de grado a lo sumo tres tiene necesariamente \(d_R(x)\ge w(x)+2\), así que está en \(J-P\). Por ello se puede seguir añadiendo un vértice con peso \(h'\in\{1,2,3\}\) que ve al menos \(h'+2\) en R. Si M es su vecindad en P, sólo se imponen los grados disponibles \(5+w(v)\), con \(d=|M|\le5+h'\), y las cotas de P53, pues
\[
 e(P+x)=e(P)+d,\quad\psi(P+x)=\psi(P)+d-h'.
\]
En particular el exceso de la ampliación es no negativo. Las aristas de x hacia \(P-R\) son libres dentro de esas cotas. Es fundamental considerar los casos \(d>h'+2\) cuando no se alcance la cota del exceso. La elección de R fuerza la existencia de al menos una continuación en todo contraejemplo.

### Raíces y profundidades

La comprobación [pruebas/salto61.cpp](pruebas/salto61.cpp), reproducible en C++20, aplica esta regla en las cuatro posibilidades de P53. En la tabla, la última columna da el orden que sería obligatorio alcanzar. Todas las raíces se extienden a lo sumo hasta ese orden y siempre se trabaja en menos de N vértices.

| r | exceso máximo de orden r | raíz | último orden |
|---|---|---|---|
| 6 | 0 | siete vértices con exceso 2 | 11 |
| 7 | 1 | siete vértices con exceso 1 | 12 |
| 7 | 0 | siete vértices con exceso 0 | 13 |
| 8 | 0 | diez vértices con exceso 4 | 11 |

* En la primera fila la raíz se consigue añadiendo un primer grado tres a un testigo de tamaño seis, pues \(B_7=2\). Cada vértice tiene grado en la raíz al menos su peso más dos. En las filas de \(r=7\) cada grado es al menos el peso más uno más el exceso por minimalidad de r. Se recorren las \(2^{21}\) máscaras de aristas sobre siete vértices, imponiendo la cota de (15), y todos los pesos admisibles con suma fijada por el exceso. Se ordenan los vértices primero por grado, luego por peso, ambos crecientes. Entre etiquetas con igual grado y peso se puede exigir que el primer desacuerdo de dos filas, omitiendo las posiciones de ambos vértices, favorezca con un uno a la primera. En efecto una matriz de adyacencia lexicográficamente máxima en el orden de lectura por filas dentro de esta órbita satisface esa condición, por transposición de los dos vértices.
* Para \(r=8\) se usa \(Q+z\) de P53. Se recorren las 64 posibilidades de aristas entre los cuatro distinguidos. Los cinco independientes se describen por una lista no decreciente de cinco máscaras de vecinos en los cuatro, de tres o cuatro unos. Con dieciséis aristas en Q, todos los pesos son los grados menos dos y z toca a los cuatro distinguidos. Con diecisiete, se toma como cuarto el único no bajo, cuyo peso es el grado menos tres, y z toca a los tres primeros. El peso de z es su número de contactos menos dos. No se restringe la posición del no bajo dentro de una ordenación previa.

### Descartes

Se aplican a todos los subconjuntos no vacíos del conjunto parcial las cotas de P1 y P53. Para (15) basta usarlas cuando el exceso es no negativo. El mayor tamaño examinado en cada rama es a lo sumo \(\min(m,N-r+1)\). Se descarta asimismo una capa residual de mínimo cuatro y orden hasta diez obtenida por pelado, por la cota de masa inicial. El hecho de que no se detecten todos los cores pequeños con ese filtro no causa pérdidas.

En la primera rama se usa además que cualquier conjunto Q de siete con exceso dos da un marco \(H=T+Q\) de mínimo cinco. La rutina layer reconoce los bajos de Q mediante \(d_Q=w+2\), exige que sus enlaces en la capa baja induzcan bosques por P22 y aplica P46 a las aristas bajas sin triángulo interno en la capa baja de Q. Si hay un vértice ya determinado fuera de Q con \(d_Q(x)=w(x)+2\), entonces es de grado tres en el exterior del marco. Debe cubrir todas las aristas bajas por P16. En particular, por cada una de las aristas que necesitan testigo en T y de las que omite un extremo, debe ver además a ese testigo. Los testigos son distintos para aristas distintas por P46, y x dispone de \(3-w(x)\) contactos en T.

Cada descarte es necesario. Si una rama alcanza la última profundidad se imprime la configuración y se interrumpe el verificador con código de salida 1. No hay tope de nodos ni de tiempo.

El [registro del cálculo](datos/salto61.log) da para las cuatro filas respectivamente 340, 34, 8921 y 335 raíces comprobadas. En ninguna se llega a la profundidad indicada. Las columnas del registro son orden parcial, número de pruebas y número que superan los filtros locales. Por la regla de continuación quedan excluidas todas las opciones de P53. Esto demuestra \(h(m-5)=h\).


## P55. Intercambios de máximos y crecimiento desde un triángulo

Usamos los casos pendientes tras P40. Sea \(\mathcal C\) una componente del grafo de inclusión de máximos de los tamaños \(m-1,m\) que contiene algún máximo de tamaño \(m-1\). Llamamos bases a los de tamaño \(m-1\) de esa componente y L a su intersección.

**Parte fija.** Para toda base X se tiene \(d_X(y)\ge4\) si \(y\in L\). En efecto si fuese tres, de los al menos \(8-2\epsilon+2h\ge6\) vértices externos con tres vecinos en X (P2), alguno v no sería vecino de y. Pasando por \(X+v\) podríamos sustituir y por v. Además se puede pelar todo \(X-L\) hacia L con grado a lo sumo tres. Si no, quedaría \(\varnothing\ne U\subseteq X-L\) con \(d_{L+U}(x)\ge4\) para todo \(x\in U\). Siguiendo un camino hasta una base que omite a un miembro de U, el primero en salir de U tendría grado al menos cuatro en el momento de salir, cuando por P15 debe tener grado tres. La misma prueba vale para cada máximo de orden m en la componente. En particular, si \(|L|\ge3\) y \(h(|L|)=h\), entonces L es máximo y todas las retiradas son de grado tres por P1. Esto se aplica siempre para \(h=0,\ |L|\ge3\) y, por P54, para \(|L|\ge m-5\) en ambas paridades.

**Extensión de un prefijo.** Sea I un máximo de tamaño \(i\le m-1\) con \(h(i)=h\) y \(i\ge3\), ampliable a una base X añadiendo sucesivamente vértices con tres vecinos anteriores. Si \(i<m-1\), *cualquier* ampliación de I por un vértice v con tres vecinos en I vuelve a ser ampliable en la misma componente. Incluso se puede exigir evitar un conjunto prohibido Z si ya se tenía \(X\cap Z=\varnothing\) y \(v\notin Z\).

En efecto, si v ya está en X, se adelanta en la construcción justo después de I. No tiene vecinos entre los vértices que salta porque ya tenía tres en I. Si no está en X, por P1 tiene exactamente tres vecinos en X y ninguno en \(X-I\). Se añade v y se suprime el último vértice de la construcción de X, que no pertenece a I. Ambas operaciones son aristas de la componente y la nueva base tiene una construcción con prefijo \(I+v\). Por inducción toda sucesión desde I de pasos con tres vecinos anteriores de longitud hasta \(m-1-i\) se prolonga hasta una base, con la misma cláusula de exclusión. En particular cualquier otra base construible desde I se alcanza con estos intercambios.

**Componentes en \(h=0\).** Todas las bases son saturadas. La componente queda determinada exactamente por la clase de una clique terminal de cuatro, donde se conectan dos cliques de todo G si comparten un triángulo. En efecto dos bases unidas por un máximo de m vértices son obtenidas por eliminación de un vértice de grado tres de ese máximo saturado. Por P31 sus cliques terminales son de la misma clase. A la inversa, dado un triángulo final de una base, se puede comenzar la construcción por él con cualquier cuarto vértice adyacente a los tres, por la extensión anterior. En la nueva base los cuatro forman una clique terminal, y podemos comenzar por cualquiera de sus triángulos. Propagando a través de la clase se llega a todo triángulo de ella y desde allí a todas las bases construibles desde ese triángulo.

**Un solo candidato.** Aún con \(h=0\), si \(x\in L\), elijamos un triángulo terminal que omita x, posible dentro de cualquier clique terminal. Añadamos vértices distintos de x con tres o más vecinos en el conjunto ya construido hasta no poder continuar. El conjunto D resultante tiene \(3\le d=|D|\le m-3\) y es saturado. El único vértice con más de dos vecinos en D es, entre los exteriores, x, que tiene exactamente tres. En efecto antes de \(m-1\) cada añadido tiene exactamente tres vecinos por P1 y admite prolongación a una base. Alcanzar \(m-1\) excluiría a x de una base, y detenerse antes requiere alguna ampliación. En \(m-2\) habría por lo menos \(4-2\epsilon\ge2\) candidatos por P2. Esto prueba la afirmación. Más precisamente la misma detención vale desde un prefijo ampliable que omita x en cualquier meseta \(h(i)=h\), con \(e(D)=3d-6-h\) en lugar de saturación si h es positivo.

**Crecimiento posterior.** Una vez alcanzada cualquier base, el crecimiento por tres vecinos alcanza todo G. Incluso si se prohíbe un conjunto Z de hasta dos vértices exteriores a la base, se llega a \(V-Z\). Si se detuviera en un conjunto cuyo complemento es J, cada miembro de \(J-Z\) tendría grado al menos seis en J. Tras salir de la base se pueden añadir al menos \(6-|Z|\) vértices de su capa de grado cinco, de modo que \(|J|\le m\). Si \(|J|\ge3\), la suma de grados sería al menos \(6(|J|-2)\), que sólo puede dar igualdad por P1. Esto obliga a que los dos vértices de Z sean aislados y los demás de grado seis en J, imposible por P1 en \(J-Z\) o por tamaño. Con \(|J|<3\) es inmediato que \(J=Z\).

## P56. Parejas de cliques de cuatro en orden par

Trabajamos en \(n=2m,\ h=0\) tras P40. Hipótesis adicional \(\mathcal U_0\): **todo** máximo de tamaño \(m-1\) tiene un único vértice de grado tres. Es más fuerte que la hipótesis de P43, que además sólo se usó en orden impar.

Para todo máximo E de \(m-2\), sus grados tres ven a todos los padres \(P=(V-E)_5\), pues añadir a E un padre da un máximo de \(m-1\) con ese padre de grado tres. Así \(4\le |P|\le5\) por P2. En cualquier máximo T de \(m-3\), en \(J=V-T\) puede haber a lo sumo un vértice de grado cinco. Dos de ellos serían independientes y al añadirlos a T darían dos grados tres en el nuevo máximo. Por P2 o bien J es 6-regular o bien tiene un grado cinco, un grado siete y el resto de grado seis.

**Las cliques de cuatro en la capa de grado seis se emparejan por intersección en triángulo.** Para cada W de ellas, \(J-W\) es máximo de \(m-1\) y sus vértices de grado tres son precisamente los de grado seis en J exteriores a W que ven un triángulo suyo, por P44. Por \(\mathcal U_0\) hay uno solo. La prohibición de \(K_5\) garantiza que sólo ve tres de W. Por tanto cada clique tiene exactamente una compañera. Para la unión R de una pareja se cumple \(|R|=5\), \(e(R)=9\). Llamemos puntas a los dos vértices no adyacentes en R. Ahora \(E=J-R\) es un máximo de \(m-2\), quitando el grado tres del máximo anterior. En \(V-E=T+R\) ambas puntas tienen grado cinco, así que **cada grado tres de E ve ambas puntas**. Existe tal vértice por P1 y el valor de \(a_{m-2}\).

**Las parejas distintas son disjuntas.** Sean \(R_1,R_2\) dos uniones y \(k=|R_1\cap R_2|\). Si \(k\ge3\), P1 en la unión de orden \(10-k\) obliga a que la intersección tenga al menos \(18-[3(10-k)-6]=3k-6\) aristas. Para k igual a tres o cuatro esto da triángulo o clique. Todo triángulo de una pareja se encuentra en una de sus cliques, y la unicidad de la compañera impide tal coincidencia entre parejas distintas. Con k igual a cinco son la misma.

Si comparten dos vértices no adyacentes, son las puntas de ambas y la unión tiene mínimo cuatro. Si comparten una arista, cada extremo debe ser punta en alguna de las dos parejas, pues de ser central en ambas necesitaría \(4+4-1=7\) plazas en J. Así cada pareja tiene una punta común con la otra, y es distinta en cada caso. Ambas puntas comunes ya usan sus seis plazas dentro de la unión. Por tanto un grado tres de \(J-R_1\), que ve a las dos puntas de \(R_1\), debe estar en \(R_2-R_1\), y proporciona el cuarto vecino a la punta no compartida de \(R_1\). Lo mismo se cumple en la otra orientación, así que hay un core de ocho.

Si comparten sólo un vértice, por el grado seis de éste ha de ser punta de las dos parejas y usar sus seis plazas en la unión. De nuevo un grado tres de cada resto eleva a cuatro el grado de la otra punta. Los nueve vértices forman un core. Todos estos cores contradicen la cota de masa.

Por último hay a lo sumo dos parejas. Cualquier vértice de \(T_3\) debe tocar al menos dos miembros de cada clique por el mínimo cinco de \(T+W\) de P44. Sólo tiene cinco contactos en J.

## P57. Una obligación sobre diamantes en orden par

Mantenemos \(\mathcal U_0\) de P56. Sea E máximo de tamaño \(m-2\), \(J=V-E,\ P=J_5\), y sean \(i,j\in P\) con vecinos comunes adyacentes \(u,v\in J_6\), cuya existencia en algún J da P42. Si \(y\in E_3\) no ve a u ni a v, se da al menos una de las dos alternativas siguientes.

* Hay \(w\in J_6\) no adyacente a y que ve a los cuatro \(i,j,u,v\).
* Algún vecino de y de grado cuatro en E ve exactamente uno de i,j y a ninguno de u,v.

En efecto \(T=E-y\) es máximo de orden \(m-3\). En \(J+y\) los cuatro \(i,j,u,v\) tienen grado seis, e y es el único de grado cinco. En particular los vecinos de y en esa capa de grado seis pertenecen a los padres originales P, pues sus otros posibles vecinos en J son elevados de grado al menos seis a grado al menos siete. Son, por tanto, independientes. Si cada triángulo de entre \(iuv,juv\) está en una clique de cuatro de grado seis de \(J+y\), ambas cliques pertenecen a la misma pareja por P56. Son distintas por la independencia de los padres y han de compartir un triángulo \(uvw\) cuyas puntas son i y j. El cuarto w, vecino de i, no puede ser padre en J y tiene por ello grado seis en J y no ve a y. Es la primera alternativa.

En otro caso podemos elegir \(Q=\{i,u,v\}\), tras renombrar, sin clique de ese tipo. Entonces \((J+y)-Q\) tiene mínimo cuatro. Ningún grado seis ve todo Q y el único grado cinco lo toca una sola vez. Por tanto \(T+Q\) es 3-degenerado. Es un máximo de m vértices, pues los tres vértices de Q tienen dos contactos cada uno con T y aportan nueve aristas con las internas. Al retirar un grado tres z obtenemos un máximo de \(m-1\). Los vértices de Q tienen grado cuatro en la unión, así que \(z\in T_3\) y omite todo Q. Como el complemento del nuevo máximo tiene mínimo cinco y tanto y como j quedaron de grado cuatro al retirar Q de \(J+y\), z ve a ambos. En particular \(z\in E_4\), lo que prueba la segunda alternativa.

## P58. Movimiento de los vecinos comunes cuando no hay cliques de cuatro

Suponemos ahora la ausencia de \(K_4\). Por P1 y P40 esto sólo es posible en orden impar con \(h=1,\ g=0,\ 13\le m\le28\), y
\[
 f(t)=3t-7\quad(4\le t\le m).
\]
En efecto \(f(4)\le5\) y h es no decreciente. Todo máximo entre cinco y \(m-1\) tiene mínimo tres y es 3-degenerado. Usamos P7 y P11. En un marco mínimo con triángulo bajo \(K=\{u,v,k\}\), sean A y B las dos alas máximas de tamaño \(m-1\). Todo grado tres de cada ala ve exactamente dos de K, por el mínimo cinco de los dos marcos y la prohibición de \(K_4\). En particular, en cualquier marco mínimo todo triángulo bajo tiene una **oreja**, es decir, un cuarto vértice bajo que toca dos de sus miembros. Basta quitar el triángulo y tomar un grado tres del ala correspondiente.

Sea S el conjunto formado por k, los vértices de \(A_3\) adyacentes a u y v y los de \(B_3\) adyacentes a ambos. Denotemos por a,b sus cantidades en A,B, respectivamente. Pongamos \(L=A-S,\ M=B-S,\ R=S+\{u,v\}\). Entonces
\[
 a,b\le3,\qquad s=|S|=a+b+1,\qquad |L|=m-1-a,\quad |M|=m-1-b.
\]
En efecto u y v ven tres en cada ala. Sus vecinos comunes son independientes por la ausencia de \(K_4\). Cada elemento de S ve tres en L y tres en M. Además L y M son máximos de sus tamaños porque se han retirado conjuntos independientes de grados tres.

Cualquier distribución de S en cantidades a,b,1 en las dos alas y el triángulo, respectivamente, mantiene todo lo anterior. En efecto las nuevas alas son máximas por las incidencias, por lo que los complementos tienen mínimo cinco. Los tres vértices centrales tienen grado cinco en ambos complementos. Así siguen siendo marcos mínimos por P16.

### Densidad en torno a S

Para \(x\in L_3\) tenemos
\[
 d_R(x)\ge b+2 .
\]
En efecto, si ve ambos centros u,v, no ve a S y debería haberse incluido en S por su grado tres en el ala original y su adyacencia a ambos centros. En otro caso, al elegir b vértices de S para el ala contraria pueden omitirse hasta b de sus contactos con S. El mínimo cinco del marco propio da \(d_{\{u,v\}}(x)+(d_S(x)-b)_+\ge2\), de donde la cota. Si \(a,b\ge1\) y x omite u,v debe tener \(d_S(x)\ge b+3\). En caso de igualdad en \(b+2\), se podrían añadir a L los \(a-1\) miembros de S que omite. Es un máximo de \(m-2\) en cuyo complemento u,v son adyacentes de grado seis con al menos \(b+2\ge3\) padres comunes, contra P43 aplicada a x. Lo mismo vale en la otra orientación.

Para \(x\in L_3,\ y\in M_3\) se tiene
\[
 (d_R(x)-b-2)+(d_R(y)-a-2)+[xy\in E]\le1. \tag{17}
\]
En efecto \(e(R)=2s+1\) y \(e(R+x+y)\le3(s+4)-7\). El tamaño es a lo sumo once. En particular existe a lo sumo una unidad de holgura entre las dos cotas anteriores.

### No pueden darse \(a,b\ge2\)

Si a o b vale tres, el grado tres del lado que ha perdido los tres contactos de cada centro debe aportar al menos \(3+2+1=6\) contactos si también el otro valor es tres, imposible. Con valores tres y dos, en el complemento del resto de tamaño \(m-3\) los centros tienen grado siete y seis padres comunes en S, contra P23.

Sean ahora \(a=b=2\). Por (17) se puede elegir un lado, L, con un \(x\in L_3\) que ve exactamente cuatro de R. Ve un solo centro, digamos u, por la cota reforzada y la elección de S. Cada centro tiene una sola plaza en L. Sea z de grado tres en \(L-x\), que es máximo de su tamaño. Se cumple
\[
 d_{R+x}(z)\ge4 .
\]
Si omite a x, es otro miembro de \(L_3\). Si ve a x, es de grado cuatro en L. Para incumplir la cota debería ver a lo sumo dos de R. Elijamos los dos que pasan de S al ala contraria de forma que entre ellos estén todos los vecinos de z en S. En el marco propio z ha de ver un centro por el mínimo cinco. No puede ser u, y si ve a v, queda bajo y la arista zv necesita un tercer bajo. Es imposible pues v no tiene otro vecino en L y z no tiene más vecinos en el centro del marco.

En \(R+x+y+z\), con \(y\in M_3\), esta aportación obliga a \(d_R(y)=4\) por (17) y P1. El mismo argumento en el otro lado da \(z'\) que aporta al menos cuatro más. En once vértices de \(R+x+y+z+z'\) hay al menos \(11+4+4+4+4=27\) aristas frente al máximo 26.

### Imposibilidad de \(a=3,\ b=1\)

Aquí \(s=5\), los centros no ven L y \(d_R(x)\ge4,\ d_R(y)\ge5\) para todo \(x\in L_3,\ y\in M_3\). Por (17) se dan ambas igualdades. Todo x ve cuatro de S. Todo y ve un centro y cuatro de S por P43 en M y la elección de S, por lo que no ve a nadie de L. El conjunto \(R+x+y\) es máximo de tamaño nueve.

Fijemos x e y. Hay un z de grado tres en \(L-x\). Debe ver a x, pues si no vería a cuatro de S, imposible por P1 en tamaño diez. Así \(z\in L_4\), y \(d_S(z)\le2\) otra vez por P1. Tiene que ver a dos de S para que, al pasar cualquier miembro de S al otro lado, mantenga grado al menos cinco en el marco propio.

Llamemos q y r a esas dos puntas, con r elegida adyacente a x. Usemos el marco
\[
 H=L+(S-q)+\{u,v\}
\]
con exterior \(M+q\). Los centros y las cuatro puntas de H son bajos, z también. La arista rz necesita un tercer bajo w, que debe pertenecer a L porque z no toca a los centros y las puntas son independientes. Todo miembro de \(L_3\) tiene grado al menos seis en H, por lo que \(w\in L_4\) y su único contacto con \(S-q\) es r. Por el mínimo cinco al cambiar de distribución, también ve a q.

El triángulo rzw tiene una oreja. Los cinco vecinos de r en H son \(u,v,x,z,w\), y x no es bajo, mientras que los centros no ven a z ni a w. Por ello la oreja l ve a z y w. Debe estar en L y no puede ver a q por la prohibición de \(K_4\) sobre \(q,z,w,l\). No es de \(L_3\) ni de \(L_4\), pues todo bajo de \(L_4\) en H ve a q por el cambio de distribución. Así es de grado cinco en L y omite S.

En \(V-M\) los vértices z y w tienen grado seis, son adyacentes y tienen los tres vecinos comunes de grado cinco q,r,l. Pero \(y\in M_3\) no ve a z ni a w, contra P43. Esto termina el caso. Las conclusiones también se aplican intercambiando los lados.

## P59. Tampoco hay tres en una sola ala

Continuamos P58. Si \(a=3,b=0\), escribamos \(S\) para las cuatro puntas y \(L=A-S\). Los centros u,v no ven L. Para cada \(s\in S\) hay marco de triángulo \(u,v,s\) con alas \(L+(S-s)\) y B. Por maximalidad de la lista S, ningún miembro de \(B_3\) ve a ambos centros. Cada uno ve por tanto un centro y las cuatro puntas. Sólo hay uno, y, pues dos de ellos junto con los centros y S formarían un core. Denotemos por u el centro que ve a y. Escribamos
\[
 M=B-y,\quad U=\{u,v,y\},\quad C=U+S .
\]
M es máximo de \(m-2\). En C, U induce el camino \(v,u,y\), S es independiente y los dos grupos son completos entre sí. Las catorce aristas de C dan \(f(7)\), por lo que **cada vértice exterior ve a lo sumo tres de C**. Ninguno de U ve L, y cada s tiene tres vecinos en L y dos en M. En M, u tiene dos vecinos y v,y tienen tres cada uno.

### Vecinos en M y los dos marcos

El ala \(M+v\) es máxima y permite el mismo marco con centros u,y y las cuatro puntas S. En efecto v tiene grado tres hacia M, y en el complemento \(L+S+u+y\) los centros y las puntas son bajos. Si en \(M+v\) algún grado tres viera a u e y, se estaría en el caso \(a=3,\ b\ge1\) ya excluido. Por ello se aplica la misma unicidad que en B. Concluimos que todo \(z\in M_3\) ve a y y a v.

Para cualquier \(s\in S\), por P7 tenemos los dos marcos
\[
 H=L+S+u+v,\qquad H_s=M+U+s .
\]
Los vértices de \(S-s\) son grados tres en el exterior de \(H_s\), así que cada uno cubre todas las aristas bajas. En \(H_s\) son bajos los cuatro de \(U+s\), que forman un diamante. Ningún bajo de M puede ser vecino de s, pues tendría que ver a \(S-s\) por la cubierta de esa arista, y no puede ver a los cuatro de S.

Afirmamos que todo \(z\in M_3\) ve también a u. Si no, elijamos dos puntas s,t omitidas por z, posibles por la cota de tres en C. En \(H_s\) es bajo y debe triangular sus dos aristas a v e y. Necesita dos vecinos distintos de \(M_4\), pues \(M_3\) es independiente y un bajo de \(M_4\) sólo ve a uno de \(U+s\). Ambos ven a t, pues t cubre las dos aristas de z con ellos. Por tanto ya no son bajos en \(H_t\) y allí z requeriría otros dos vecinos en M, imposible. Este es el argumento E52.1. En particular \(M_3\) no ve a S.

Todo \(w\in M_4\) ve al menos dos de U. Si no viese a ninguno, el mínimo cinco en todos los \(H_s\) le exigiría ver las cuatro puntas. Si viese a uno solo c, quedaría bajo en cada \(H_s\) con s no vecino, al menos dos elecciones. Para triangular cw necesitaría otro bajo de M vecino de c y de w. No puede ser \(M_3\), que es alto. Puesto que c tiene al menos un vecino en \(M_3\) y a lo sumo tres vecinos en M, queda un único candidato l, de \(M_4\). En los dos marcos \(H_s,H_t\) considerados, l tiene que omitir a s,t. Entonces la arista baja wl de \(H_s\) no está cubierta por t.

En resumen, para \(d_M(x)+d_U(x)=5\) con \(x\in M\), necesariamente \(d_M(x)=5,\ d_U(x)=0\), y siempre \(d_M(x)+d_U(x)\ge5\). En \(H_s\) no hay aristas bajas entre los del diamante y los de M. Tampoco puede haber una arista baja dentro de M. Estaría en un triángulo bajo y éste tendría una oreja, dando dos triángulos enteramente en M. Cada miembro de \(S-s\) ve a dos vértices de cada uno y sólo tiene dos contactos en M. Por tanto los extremos de la arista común a ambos triángulos ven a los tres de \(S-s\), lo que con C da \(14+6+1>f(9)\). En \(H_s\) sólo es activo el diamante. En H sólo es activo el libro sobre uv con puntas S, pues y no ve L y por tanto no hay aristas bajas dentro de L, y las aristas de una punta con un bajo de L no podrían triangularse.

### Dos cotas incompatibles

Sea \(J=V-L\), de tamaño \(m+5\). Se tiene \(|J|\le28\). Si \(n<37\) es inmediato. En otro caso usamos P25 en el cruce P11 sobre \(u,v,s\). Para H como primer marco, un prefijo de dos vértices del exterior se elige con y seguido de un grado tres de M. El primero ve sólo activos en H y el segundo sólo tiene dos vecinos en L, pues ve a todo U. De hecho el primer vértice es forzoso y cualquiera en el segundo paso sirve. Para \(H_s\), los tres de \(S-s\) se pueden quitar en cualquier orden al comienzo de la eliminación del exterior. Los dos primeros ven en total a lo sumo cuatro de M. Así (6) con los números efectivos de altos \(i,j\) y bajos \(l,l'\) de P25 da
\[
 l\le3+\lfloor i/2\rfloor+2,\qquad
 l'\le1+\lfloor j/2\rfloor+4.
\]
En P16 y P25, \(i+j\le7,\ m-1\le10+l+l'-1\), luego \(m\le23\).

Ahora apliquemos P29 a L de orden \(m-4\). Valen las reglas 1–3 y el recuento (9) con \(D=-4\), sin necesitar la restricción \(g>0\) de las cotas numéricas posteriores. En J hay cuatro padres de S y posiblemente t más en M. Los tres miembros de U son de grado ocho y tienen exactamente cuatro vecinos padres, todos de S, por la cota \(d_M(x)+d_U(x)\ge5\) y la caracterización del caso de igualdad para los de M. Cada vecino suyo en M tiene grado al menos seis en J y si tiene grado seis no ve S. Para mejorar el coste de U en (9) descartamos primero la existencia de padres adicionales.

Sea B el número de vértices de grado siete y Z el número de los de grado ocho fuera de U. Se tiene \(B+2Z=2+t\). Con (9) sin mejora resulta
\[
 |J|\ge -124+3\cdot35+20B+26Z=-19+20B+26Z .
\]
Si \(t\ge2\) serían al menos 33. Si \(t=1\), con cinco padres a lo sumo, el coste de cada miembro contado por Z es al menos 31 en (9). Se obtiene \(|J|\ge -19+20B+31Z\ge32\) por \(B+2Z=3\). En particular t es cero.

Por tanto ningún miembro de U ve hijos en el sentido de P29, pues ningún vecino de grado seis suyo tiene padre. En la cuenta de capacidad de (9) se puede usar cero en lugar de \(C_4=4\) para cada uno de los tres, lo que aumenta su coste de 35 a 39. Si \(Z=1\), el grado ocho fuera de U ve a lo sumo tres de S por la cota de C y cuesta al menos 36. Los dos casos dan
\[
 |J|\ge -124+3\cdot39+\min(40,36)=29,
\]
contradicción. Junto con P58 queda probado que para toda elección inicial de arista, salvo invertir alas,
\[
 (a,b)\in\{(0,0),(1,0),(2,0),(1,1),(2,1)\}.
\]

## P60. El caso de dos puntas frente a una

Mantenemos la hipótesis sin \(K_4\) y tomamos \(a=2,b=1\) en P58. Hay cuatro puntas S y seis vértices en R, con nueve aristas. El siguiente lema usa las observaciones E67.2 y E67.3, cuya demostración se incluye aquí.

**Lema.** M tiene un único grado tres y. Ve un centro y tres puntas. En \(M-y\) hay un único grado tres r, y éste es vecino de y y de ambos centros.

Cada centro tiene un vecino en L y dos en M. Si \(w\in M_4\) y \(d_R(w)\le2\), entonces w ve a ambos centros. En caso de omitirlos podríamos retirar los dos contactos de S, o menos, al formar el marco que contiene M, violando su mínimo cinco. Si ve un solo centro c, sea s su único contacto en S, o una punta arbitraria si no existe. Retirando de S las dos puntas s,t para pasarlas al ala contraria, w queda bajo viendo sólo a c en R. Para triangular cw necesita como tercer bajo al otro vecino l de c en M. La punta t tiene que ver a l para cubrir wl, por P16. Al variar t, l ha de ver a los tres de \(S-s\) además de c. En cada marco conservaría al menos dos puntas y c además de sus al menos tres vecinos en M, imposible para un bajo.

**Contacto forzoso.** Sea \(J=V-M\), con los cuatro de S como padres. Para c,d adyacentes de \(J_6\) con dos padres comunes \(p,q\in S\), todo grado tres y de M ve a c o d. Si omite ambos, debe ver a p y q por P41. En el marco \(M+c+d+p+q\) de P7 es bajo. Las aristas yp,yq necesitan terceros bajos de M, pues p,q no son adyacentes y c,d no ven a y. Cada uno tiene grado al menos cuatro en M porque \(M_3\) es independiente, luego tiene grado cuatro y sólo una plaza para tocar al cuarteto añadido. Así son dos terceros distintos. Cada uno tiene al menos tres contactos con R por el primer párrafo, pues ve a alguna punta. Al agregarlos a \(R+x+y\), con \(x\in L_3\), cada uno aportaría al menos cuatro aristas contando la de y. Se supera \(f(10)\) por (17).

En particular si \(x\in L_3\) ve a tres de R debe ver un centro c y dos puntas por P58. En J forman x,c una pareja de la regla anterior. Todo \(y\in M_3\) ve a x o a c.

**Sucesor de x.** Si ese x es el único de \(L_3\), al quitarlo queda un z de grado tres. En L era de grado cuatro y vecino de x. Si \(d_R(z)\le2\), ve exactamente dos de S y omite ambos centros. En efecto c ya está ocupado, y si viese al otro centro, al trasladar su posible contacto de S quedaría bajo unido al segundo centro sin posibilidad de triangular esa arista, pues es el único contacto de ese centro en L. Si no ve centros necesita al menos dos puntas por el mínimo cinco. Así en el caso \(d_R(z)\le2\) es de grado seis en J y ve dos padres p,q. En \(J-p\) se ha de triangular zq. El tercero w es de grado seis en J y ve a p, pues no puede ser padre por la independencia. Pertenece a L ya que z omite ambos centros. Todo y de \(M_3\) ve a z o w por la regla de contactos.

Cada \(y\in M_3\) ve un centro y al menos tres puntas por P58 y P43 en M. No puede ver a los cinco miembros posibles de R, ni puede haber dos grados tres \(y,y'\) en M. En efecto en el primer caso \(R+x+y\) sería máximo de orden ocho y en el segundo \(R+x+y+y'\) sería máximo de orden nueve, para cualquier \(x\in L_3\), por (17) y P1. En ambos casos x tiene tres contactos con R y ninguno con y, por lo que ve necesariamente al centro que ve y. Así x es único. Su sucesor z aporta a lo sumo tres aristas al máximo ya formado, una de ellas hacia x. Por el párrafo anterior se obtiene el compañero w. No hay plaza de z hacia y, ni de w hacia y, porque w, si no es x, ya aporta tres contactos con p,q,z. Contradicción.

Fijado ya el único \(y\in M_3\), hay un máximo P de orden entre ocho y diez formado por R,y y entre uno y tres miembros de L. Si algún \(R+x+y\) es máximo ya lo tenemos. Si no, todos los x ven tres de R y omiten y, por lo que de nuevo x es único. El sucesor z aporta al menos tres por el mismo argumento de sus contactos con R. Si aporta cuatro se alcanza la igualdad. Si aporta tres, omite a y y necesita al compañero w, que ve a y. En particular \(w\ne x\), y al incorporar w se aportan al menos cuatro aristas hacia p,q,z,y, lo que da la igualdad.

Por último hay un grado tres r en \(M-y\). Ve a y y tiene grado cuatro en M. Como P ya es máximo, r ve a lo sumo dos de R. Por el primer párrafo ve a los dos centros. Es único, pues el centro que ve y sólo dispone de otra plaza en M.

## P61. A cuatro pasos de la mitad hay a lo sumo tres candidatos

Seguimos sin \(K_4\). Sea T un máximo de tamaño \(m-4\), \(J=V-T\), \(P=J_5\), \(p=|P|\). Aquí \(D=-4,\ |J|=m+5\le33\). Usamos P29 con sus conjuntos de hijos, los demás de grado seis, B de grado siete y Z de grado ocho. Para cada \(w\in Z\) llamamos \(r_w\) al número de padres que ve. Se tiene \(r_w\le3\). En efecto si viese cuatro padres, otro de grado ocho adyacente los vería también por P29. Retirando tres padres comunes, la pareja y el cuarto padre forman un triángulo bajo y los tres retirados se cuentan en una misma ala de P58, contra P59 y P58.

### Mejora de la capacidad

Para un w de grado ocho con tres padres S, afirmamos que en (9) puede usarse \(C_3=6\) en vez de nueve. Sólo aquí S denota la terna de padres de w. Cada padre es independiente de los demás y \(T+S\) es un máximo de tamaño \(m-1\). En \(H=J-S\), w es bajo. Cada bajo de H tiene tantos contactos en S como su grado en J menos cinco. En cada triángulo bajo los tres de S ven dos vértices cada uno. Por tanto las tres cantidades de contactos suman seis.

Sean d los hijos que ve w, contados por su número, y h el número de ellos cuyo padre pertenece a S. Sólo estos h intervienen en asignaciones a w según P29, aunque los d completos cuentan como incidencias directas. A cada uno de los h, bajo en H, le hace falta triangular su arista a w con un vértice de B que ve a los otros dos padres de S, por la suma de seis. En adelante llamamos soporte a un vecino de w en B con dos padres en S que ve al menos uno de los h hijos. Cada soporte ve sólo hijos del tercer padre entre los h, por P29. Y a lo sumo dos de ellos, pues con tres, al usar como triángulo w, el soporte y un hijo, habría dos padres en un ala y dos hijos en la otra adyacentes a w y al soporte, contra P58. Para vecinos de w de grado seis sin padre, cada uno puede recibir en la cuenta a lo sumo una pareja si los h se distribuyen en dos grupos de hermanos, y ninguna si pertenecen a un solo grupo. Esto usa la regla 1 de P29.

Contando las \(5-d\) plazas después de los padres y de los hijos podemos acotar la contribución efectiva, es decir, d más las asignaciones.
* Con \(d=0,1\) es a lo sumo cinco. Con \(d=5\) no hay asignaciones.
* Con \(d=4\), si \(h>0\) la única plaza restante debe ser un soporte, que aporta a lo sumo dos. Si se alcanza seis, las dos asignaciones son de B y se hacen a través de un único soporte.
* Con \(d=2\), si hay dos grupos de hermanos, todo vecino aporta a lo sumo uno. Si los dos hijos son del mismo padre en S, las incidencias de los soportes con ellos suman a lo sumo cuatro, pues entre tres soportes y los dos hijos sólo cabe un bosque en el entorno bajo de w por P22. Con \(h\le1\) se obtiene a lo sumo cinco. Si se alcanza seis, las cuatro asignaciones proceden de B.
* Con \(d=3\) hay dos plazas. Para \(h\le2\), o bien son de dos grupos, que necesitan ambos soportes y permiten sólo dos asignaciones en total, o bien todos pertenecen a uno y entre los dos soportes y dos hijos hay a lo sumo tres incidencias por el bosque. Con un solo soporte no puede haber asignaciones de parejas si sólo hay un grupo. Para \(h=3\) se requieren dos soportes y no caben tres grupos. En todos los casos en que se alcanza seis deben proceder de B las tres asignaciones.

Falta descartar en el último caso cuatro incidencias cuando \(d=h=3\). Los dos soportes verían dos hijos cada uno, por tanto los tres hijos tienen el mismo padre y los dos soportes b,c se reparten las parejas \(\{i,j\},\{j,k\}\), respectivamente, pues hay que cubrir a los tres. En H tomemos el triángulo w,b,i. La arista wb tiene como vecinos comunes a los dos padres de b en S y a i,j. No hay más. En efecto todos los vecinos de w en J son S, los tres hijos y los soportes, y w tiene grado ocho allí. El tercer padre no ve a b, k tampoco y c no puede ver a b porque b,c se harían bajos adyacentes al retirar sólo sus dos padres. Por tanto se da \(a=2,b=1\) de P58, con dos padres en el exterior \(T+S\) y j en la otra ala. P60 exige otro vecino común de la arista entre los dos centros en el resto M, imposible. Esto prueba la mejora de capacidad.

### Población

En (9) cada miembro de Z cuesta ahora al menos \(63-6\cdot3-6=39\) y cada miembro de B al menos veinte. Como \(p+4=|B|+2|Z|\), si \(p\ge5\) ya sería \(|J|\ge -124+9\cdot39/2>33\). Para \(p=4\), si \(|Z|\le2\) tenemos \(|J|\ge-124+2\cdot39+4\cdot20=34\). Si \(|Z|=4\), B es vacío, de modo que no se puede alcanzar la capacidad seis para ningún miembro de Z con tres padres y la cota también excede 33.

Quedaría \(|Z|=3,\ |B|=2\) y la cota es exactamente 33. Se exige alcanzar seis en los tres de Z, todos con tres padres. Así cada uno tiene al menos dos asignaciones de B. Son incidencias distintas, pues P29 las asigna una vez cada una. Si un soporte es vecino de t de esos tres vértices, puede aportar a lo sumo \(\min(2t,5-t)\) incidencias asignadas, al tener que reservar dos plazas para padres y t para esos vecinos. El máximo es tres y sólo se da para \(t=2\). Por tanto ambos soportes aportarían tres, y cada miembro de Z recibiría dos asignaciones. Como hemos visto, alcanzar seis con dos asignaciones requiere que ambas provengan del mismo soporte, lo que impide repartirlas en tres y tres. Se concluye
\[
 |(V-T)_5|\le3\qquad (|T|=m-4).
\]

## P62. Restricciones numéricas en el caso de dos puntas frente a una

Seguimos con las hipótesis y notaciones de P60, pero en P62–P64 usamos \(J=V-L\), de tamaño \(m+4\). Sean \(P=J_5,\ p=|P|=4+t\) y \(S=\{0,1,2,3\}\subseteq P\), donde 0 es la punta que y omite. Escribamos \(Q=S-0\) y nombremos u al centro visto por y. Los tres vértices u,v,y tienen grado siete en J y ven respectivamente a S,S,Q. Denotaremos por B los **demás** de grado siete y por Z los de grado ocho. Así
\[
 |B|+2|Z|=1+t
\]
por P2 con \(D=0\). Recordemos que r de P60 pertenece a \(J_6\), no ve a S y ve a u,v,y.

### Contactos de los tres vértices distinguidos

Usamos un conjunto máximo W de orden entre ocho y diez formado por \(R+y\) y algunos miembros de L, como en la prueba de P60. Todo miembro de \(M-y\) tiene a lo sumo tres contactos con \(R+y\) por P1. En particular ningún miembro de B puede ver tres de S. Si los viese, por P23 tendría un compañero adyacente de grado siete que vería a esos tres. Éste no puede ser u,v,y por la cota de tres contactos. Las dos parejas adyacentes, u,v y el miembro de B con su compañero, y los tres padres comunes, formarían un core de siete.

Ninguno de u,v,y toca a \(P-S\). Para u resulta de sus dos vecinos y,r en M. Si v tocase un padre adicional, P23 exigiría un compañero que viera los cinco padres. No puede ser u y r es de grado seis. Si y tocase otro padre, su compañero de P23 debería ver a ese padre y a todo Q, lo que ya es imposible.

Tomemos \(x\in L_3\) y pasemos a \(J+x\). Sus padres son x y los de P que x no ve, pues los demás grados sólo pueden aumentar. Por P61 x debe tocar al menos \(2+t\) padres, de donde \(t\le3\). En la igualdad x vería a cinco padres y a nadie más en J. En \(J+x\) hay tres padres incluyendo a x. Los vértices u,v,y no ven a ningún padre y cuestan al menos 25 cada uno en (9). Cada otro grado siete cuesta al menos 20 y cada grado ocho al menos 45 porque no ve a x. Las plazas de u,v,y utilizadas en uv,uy no pueden contarse como incidencias con hijos, así que a (9) se suman además cuatro. Como fuera de los tres primeros la cantidad de grados siete más el doble de la de grados ocho es cuatro, resulta
\[
 m+5\ge -124+75+4+80=35,
\]
contra \(m\le28\). Por tanto \(0\le t\le2\).

### Los hijos que pueden ver a u,v,y

Un hijo es un miembro de \(J_6\) con vecino en P, necesariamente único por P23. De los hijos cuyos padres están en S, sólo los de 0 pueden ver a alguno de u,v,y y sólo a y.

En efecto u no puede, pues sus dos vecinos y,r en M no son hijos de S. Si v viese un hijo de i en S, al quitar i y otro de S ambos serían bajos. No podrían triangular su arista, ya que r sigue de grado seis, u no ve al hijo y ningún padre no retirado lo ve.

Para y necesitamos un contacto adicional. Sea z cualquier grado tres de \(M-y-r\), que es máximo de su tamaño. Ve a r por la unicidad en P60. El conjunto \(W+r\) es máximo porque r aporta tres aristas. Si z omitiese a y, sería de grado cuatro en M y vería a lo sumo dos de R. La regla inicial de P60 le exigiría ver a u, que ya tiene sus dos plazas ocupadas por y,r. Así z ve a y,r y tiene grado cinco en M y a lo sumo un vecino en R. No puede omitir R entero, pues entonces sería otro padre visto por y. Tampoco puede ver a \(i\in Q\). Si así fuera, retirando i y otro \(j\in Q\) de J quedarían y,z bajos adyacentes. El tercero de su triángulo no puede estar en R porque z ya no toca a R en ese marco, ni ser r de grado seis. Sólo queda el tercer vecino l de y en M aparte de r,z. Como j es exterior de grado tres y no ve a z, tiene que ver a l. Variando j, l ve a los dos de \(Q-i\) además de y,z, contra la maximalidad de \(W+r+z\) de orden a lo sumo doce. Por tanto z ve a v o a 0 y no tiene otros contactos en R. Su grado en J es seis.

Si el último vecino l de y en M fuese hijo de \(i\in Q\), al quitar i y otro de Q de J quedarían y,l bajos adyacentes. Ni r ni z bajarían a cinco, u no ve a l y el padre restante de Q tampoco. Esto prueba la afirmación.

### Cota del cruce

Para todo t se tiene
\[
 m\le25+t . \tag{18}
\]
Escribamos \(J'=V-M\). Además de los cuatro padres de S en \(J'\), hay a lo sumo cuatro padres en L. En efecto al añadir y y r a \(J'\), el grado cinco lo tienen r, la punta 0 y cualquier padre de L omitido por ambos. P61 deja espacio para sólo uno de éstos. Los contactos de y,r con L son respectivamente uno y dos.

Usemos el cruce P11 con triángulo \(\{u,v,1\}\) y alas \(A=L+\{2,3\}, B'=M+0\). Al principio de la eliminación de A se pueden poner 2,3 y en la de \(B'\) se ponen 0,y. El marco de A es \(J'-0\), por lo que la suma de \(6-d_{J'-0}\) en cualquier prefijo es a lo sumo
\[
 2+4+3=9.
\]
Los dos primeros aportan uno cada uno, hay a lo sumo cuatro padres de L en \(J'\) y 0 sólo ve a tres de L. En el otro marco \(J-\{2,3\}\) la suma análoga es a lo sumo \(2+t+4\). Los dos primeros aportan como máximo dos, los padres adicionales son t, y cada una de las dos puntas retiradas sólo tiene dos contactos en \(M-y\). En P11 las dos anchuras suman a lo sumo \(18+9+6+t\) y al menos \(q+1=m+8\). Esto da (18).

## P63. Dos hijos sin contactos con ciertos vecinos de su padre

Seguimos con J de P62, y llamamos D a los vértices de grado seis sin padre. Sea F el conjunto de hijos. Diremos que un hijo i de padre p está marcado si es vecino de un vértice que ve a p y que, además, es de grado siete o es de grado ocho con al menos dos padres. Por P62 ninguno de u,v,y marca un hijo.

**Afirmación.** Cada vértice de D ve como máximo a un hijo sin marca.

Un hijo sin marca no tiene vecinos en F. Dos hermanos no pueden tocarse por independencia de la capa baja tras quitar a su padre. Para hijos de padres distintos adyacentes, al quitar ambos padres se necesita un tercer bajo de grado siete original que vea a ambos padres por P27. Esto daría una marca.

Supongamos que dos hijos sin marca i,j tienen un vecino común c en D. Retiremos sus padres p,q (uno solo si coinciden). En el resto i y j son bajos aislados, porque no tocan hijos, ya no ven padres y no pueden tocar a un grado siete rebajado a cinco. Retiremos además a i. El mínimo cinco se conserva y toda arista baja necesita un triángulo bajo por P16 o P19. La arista de c con j exige un tercero d, que acaba de bajar a cinco por el aislamiento anterior de j. Luego d ve a i y a j. No puede ser de grado original siete u ocho, pues habría perdido además uno o dos padres entre p,q y marcaría a alguno de los hijos. Tampoco es hijo por el primer párrafo. Así \(c,d\in D\) son adyacentes y ven a i,j.

Usemos el triángulo \(T_i=\{c,d,i\}\). En \(J-T_i\) queda mínimo cuatro, ya que cada padre pierde como mucho una incidencia y no hay \(K_4\). Por eso \(L+T_i\) es 3-degenerado. Es un máximo de m vértices porque cada miembro del triángulo tiene dos contactos en L y se suma un total de nueve aristas. Al quitar el primer grado tres \(x_i\) obtenemos un máximo de tamaño \(m-1\). Tiene que ser un miembro de \(L_3\) que omite el triángulo, y ve a p y a j porque quedaron de grado cuatro y \(H_i=J-T_i+x_i\) tiene mínimo cinco. Análogamente hay \(x_j\in L_3\) que omite j y ve a i, así que los dos son distintos.

Por P60 cada miembro de \(L_3\) tiene al menos tres contactos en \(R+y\) y, si sólo son tres, tiene que ver a u. En efecto ve un centro y dos puntas en R y, al no ver a y, el centro ha de ser u. Como u sólo tiene una plaza en L, uno de los dos testigos, digamos \(x_i\), ve al menos cuatro en \(R+y\). Su quinta plaza la ocupa j. Por tanto p es de S y los únicos bajos vecinos de \(x_i\) en \(H_i\) son p,j. Ningún padre distinto de p pierde incidencias al quitar el triángulo, y un grado siete que ve a \(x_i\) pierde como mucho dos incidencias por la ausencia de \(K_4\), antes de ganar la de \(x_i\).

La arista baja \(x_i j\) requiere por ello la arista pj, así que \(p=q\). El triángulo \(x_i,j,p\) necesita una oreja por P58. Sólo es posible una vecina de j y p en J. De grado original cinco es imposible por la independencia de los padres. De grado seis sería un hijo adyacente a j. De grado siete marcaría a j y de grado ocho no podría quedar baja al perder como máximo dos vecinos del triángulo retirado. Esta contradicción prueba la afirmación.

## P64. Eliminación del caso \((2,1)\) sin \(K_4\)

Continuamos P62–P63. Calcularemos una cota inferior para m usando sólo las incidencias de los padres y de los hijos marcados. Hay a lo sumo tres vértices en \(B\cup Z\), pues \(|B|+2|Z|=1+t\).

### Restricciones sobre las marcas

Para \(w\in B\cup Z\) sea \(P_w\subseteq P\) el conjunto de sus padres. Por P23 y P62 todo miembro de B ve a lo sumo cuatro padres y a lo sumo dos de S. En efecto si viese a cinco, se necesitaría un segundo grado siete que los viera a todos por P23. Retirando dos de esos padres, los centros y un tercero dan un triángulo bajo y las otras dos puntas en cada ala contradicen P58. Si ve tres o cuatro, su compañero que ve a todos está también en B por P23 y P62.

Supongamos que \(w\in B\) ve a dos padres distintos i,j, y a un hijo c de i. Al retirar i,j la arista wc se triangula. El tercero no era padre, y no puede ser de grado siete original porque en ese caso vería a i, dando un \(K_4\) con i,w,c. Por tanto es un hijo de j adyacente a c,w. Así para cada uno de los padres que ve w hay al menos un hijo suyo visto por w. Con cuatro padres no hay cuatro plazas. Con tres, hay que reservar una plaza al compañero y quedan tres, una por padre. Los tres hijos deberían ser adyacentes dos a dos, otra clique imposible. Luego un miembro de B con tres o cuatro padres no marca hijos.

Si \(P_w=\{i,j\}\) y hay marcas de w, hay al menos una en cada grupo. Si hay una sola en cada grupo, con hijos c,d, el triángulo wcd al retirar i,j requiere una oreja. Ningún padre puede servir y un hijo adicional visto por w sería otra marca. Uno no visto por w no podría ver a c y d, pues sería hermano de uno de ellos. Hace falta otro miembro de B con los mismos dos padres, pues un grado siete con más padres que viese a ambos hijos marcaría hijos y esto se acaba de excluir. Tampoco puede ser u,v,y, que no marcan.

Si hay cuatro marcas en un grupo, sólo cabe una en el otro. Supongamos que se marcan cuatro hijos de i y uno d de j. Al retirar i,j todos los cuatro se ven con d y w. En un triángulo formado por w,d y uno de esos cuatro, los otros tres son intercambiables en una misma ala, contra P58–P59. Por último, si se marcan tres hijos de i y uno d de j, en ese mismo argumento hay dos intercambiables en el ala del triángulo y al menos uno, j, en el exterior \(L+i+j\). Por P58–P59 hay exactamente dos y uno. En la notación de P60, aplicada a la nueva arista wd, el resto del ala con una punta es \(L+i\). Su único grado tres es i. P60 exige un miembro de \(L_3\) que vea a i,w,d. Si \(i\notin S\), los tres están fuera de R, imposible porque ese miembro de \(L_3\) ya ve a tres de R al menos. Por tanto esta forma de tres y uno requiere \(i\in S\).

### Cómputo entero

Etiquetemos los padres por los enteros desde cero hasta \(3+t\), con los cuatro primeros como en P62. Dadas las listas de \(P_w\), el número \(\ell_i\) de hijos de i y el total \(\ell\) satisfacen
\[
 c_0=3,\quad c_1=c_2=c_3=2,\quad c_i=5\ (i\ge4),\qquad
 \ell_i=c_i-\#\{w\in B\cup Z:i\in P_w\},\qquad
 \ell=\sum_i\ell_i .
\]
En efecto S ve a u,v y los tres de Q también a y. Ningún otro padre tiene contactos con ellos.

Sean \(d_{wi}\) las cantidades de hijos de i marcados por w. Valen cero fuera de \(P_w\) y no exceden \(\ell_i\). Su suma en cada fila no excede las plazas que quedan tras los padres y se imponen los límites de marcas anteriores. Para Z sólo se exigen estas disponibilidades y que no marca si ve menos de dos padres. Por tanto podemos seleccionar, en cada grupo, \(f_i=(\ell_i-\sum_w d_{wi})_+\) hijos sin marca. Sea \(f=\sum_i f_i,\ g'=\sum_{i\ge4}f_i\). Hacia esos f hijos los miembros de \(B\cup Z\) aportan como máximo
\[
 K=\sum_{w\in B\cup Z}\left(d_J(w)-|P_w|-\sum_i d_{wi}\right)
\]
incidencias. Para u,v,y la cota es
\[
 K'=\min\{6,\ \min(2,f_0)+\min(3g',1+2g')\}.
\]
En efecto, en M tienen seis plazas en conjunto descontando uy. Sólo y puede tocar a hijos de 0, con a lo sumo dos plazas porque ya ve a r, que no es hijo de 0. De los hijos procedentes de fuera de S, a lo sumo uno puede ver a los tres, pues u en M sólo ve a y y r.

Los \(5f\) contactos que faltan tras los padres de los elegidos no pueden ir a otros hijos, y en D sólo cabe uno por vértice, por P63. Como
\[
 |D|=m-4-2t+|Z|-\ell,
\]
se obtiene
\[
 m\ \ge\ 4+2t-|Z|+\ell+\max(0,5f-K-K'). \tag{19}
\]
En [pruebas/p64.py](pruebas/p64.py) se recorren los subconjuntos de padres para cada miembro de B y Z, con repetición entre distintos miembros, y todos los vectores enteros de marcas permitidos arriba. El orden de los padres no se reduce por simetrías. Sólo se ignora la ordenación de la lista de vértices del mismo grado, irrelevante en (19). Los mínimos que da [el registro](datos/p64b.txt) son

| t | Listas de contactos con padres | Mínimo del lado derecho de (19) | Máximo de m por P28 y (18) |
|---|---:|---:|---:|
| 0 | 11 | 29 | 25 |
| 1 | 174 | 27 | 26 |
| 2 | 3584 | 29 | 27 |

Se excluyen todos los valores de t. Sin cliques de cuatro, para cualquier arista del triángulo elegido en P58 y salvo intercambiar alas, sólo quedan \((0,0),(1,0),(1,1),(2,0)\).

## P65. Eliminación del caso \((2,0)\) sin \(K_4\)

Por P64, en el complemento de cualquier máximo de \(m-3\) todo grado siete tiene a lo sumo tres padres. Con cuatro habría dos adyacentes de grado siete con los cuatro padres comunes por P23. Retirando dos padres, los centros y un tercero son un triángulo bajo y quedan los dos retirados y el cuarto padre en alas opuestas con respecto a esa arista central.

Supongamos \(a=2,b=0\) en P58. Para cualquier \(s\in S\) las alas del triángulo \(u,v,s\) son \(L+(S-s)\) y B. Por maximalidad de la lista S, ningún grado tres de B ve los dos centros u,v. Luego ve un centro y las tres puntas al variar s. Es único, pues dos de ellos con S,u,v serían un core de siete vértices. Sean y ese grado tres y u su centro. Escribamos
\[
 M=B-y,\quad U=\{u,v,y\},\quad C=U+S .
\]
M es máximo de orden \(m-2\). En C, U induce el camino \(v,u,y\), S es independiente y completo a U. Como \(e(C)=11=f(6)\), todo vértice exterior ve a lo sumo tres de C. Cada miembro de U ve uno en L, y en M ven respectivamente dos, tres y tres en el orden u,v,y. Cada punta ve tres en L y dos en M.

### Los dos restos

Podemos intercambiar v e y. En efecto \(M+v\) es máximo y su complemento da el mismo marco con centros u,y y puntas S. Si hubiese más puntas redistribuibles en algún lado se violaría P64. Por la misma unicidad, todo \(z\in M_3\) ve a v e y.

Para cada \(s\in S\) consideremos por P7 los marcos
\[
 H=L+S+u+v,\qquad H_s=M+U+s .
\]
Los miembros de \(S-s\) cubren cada arista baja de \(H_s\), pues son grados tres del exterior. Todo \(z\in M_3\) ve a u. En caso contrario omite al menos dos puntas s,t. En \(H_s\) es bajo vecino de v e y, también bajos. Para triangular esas aristas hacen falta dos vecinos distintos de \(M_4\), pues \(M_3\) es independiente y un bajo de \(M_4\) sólo toca a uno de \(U+s\). Los dos deben ver a t por la cubierta de sus aristas a z. En \(H_t\) ya no son bajos, así que z necesitaría otros dos, imposible. Por tanto cada grado tres de M ve a U y omite S.

No existe \(w\in M_4\) que vea exactamente uno de U y exactamente una punta. En efecto sea c su vecino en U. En los dos marcos \(H_s,H_t\) de las puntas omitidas, cw es una arista baja que requiere un tercero de M. Como c tiene a lo sumo tres vecinos en M y al menos uno en \(M_3\), que es alto en ambos marcos, queda a lo sumo un candidato l. Es bajo en los dos, por lo que omite a ambas puntas, y t no cubre la arista wl en \(H_s\).

En L, **todos salvo a lo sumo uno de los grados tres ven tres de C**. En efecto un \(x\in L_3\) ha de ver al menos dos en \(S+u+v\) y dos en \(S+u+y\) por el mínimo cinco. Si sólo ve dos de C, ambos pertenecen a \(S+u\). Si ve a u, es el único vecino de u en L. En caso contrario ve a dos puntas, y es bajo en H. Sus aristas con ambas puntas necesitan terceros bajos de L. Puesto que y cubre las aristas bajas de H y no ve a x, sólo puede ser el único vecino de y en L. Tendría que ver las dos puntas, luego sería de grado tres en L, imposible por la independencia de \(L_3\).

### Padres e hijos

Sea \(J=V-L,\ |J|=m+4,\ P=J_5,\ |P|=3+t\). Los de S son padres y los tres de U tienen grado siete y exactamente los padres S por la observación inicial. Escribamos B para los demás de grado siete y Z para los de grado ocho. Se cumple
\[
 |B|+2|Z|=t .
\]
Ninguno de B ve a todo S. Tendría un compañero por P23, que no puede ser de U por la maximalidad de C. Ambas parejas adyacentes, u,v y ese miembro de B con su compañero, y S darían un core. Los hijos de cualquier padre tienen grado seis en J y un único padre. **Los hijos de S no ven a U**. Si uno viera a un miembro de U, por su grado en J y el mínimo tres en M sería de grado tres o cuatro en M, en contra de lo probado para esos grados.

Para \(x\in L_3\), en \(J+x\) hay a lo sumo tres padres por P61. Luego x ve al menos \(1+t\) de P y \(t\le4\). Con cuatro, x vería únicamente padres y entre ellos a los tres de S por la cota para \(L_3\) y la forma de su única excepción. En \(J+x\) los tres de U son de grado siete sin padres y con cuatro incidencias entre ellos que no pueden ir a hijos. Cada grado ocho fuera de U ve a lo sumo dos padres porque no ve a x. Como en P62, (9) da \(m+5\ge -124+75+4+80=35\), imposible. Queda \(0\le t\le3\).


### Dos testigos y una segunda pareja

Conservamos las definiciones de marca y D de P63. Afirmamos que de nuevo cada vértice de D ve como máximo a un hijo sin marca. Si viese dos i,j de padres p,q, el mismo argumento inicial de P63 da dos adyacentes c,d de D que ven a ambos, y testigos distintos \(x_i,x_j\in L_3\). En efecto para cualesquiera c,d así, \(x_i\) omite el triángulo \(T_i=\{c,d,i\}\), ve a p,j y \(H_i=J-T_i+x_i\) es un marco con \(x_i,p,j\) bajos. De igual forma para \(x_j\).

Elijamos el orden de forma que \(x_i\) vea a tres en C. Ya ve a j fuera de C. En \(H_i\) ningún vecino suyo en C distinto de p puede ser bajo, pues los otros padres de S no pierden vecinos y los de U, de grado siete, pierden a lo sumo dos por la prohibición de \(K_4\), antes de ganar a \(x_i\). Si \(p\notin S\), los únicos bajos vecinos de \(x_i\) son p,j. La triangulación y la oreja son imposibles como al final de P63. Por tanto \(p\in S\), y aparte de p,j hay espacio para a lo sumo un vecino bajo z de \(x_i\). Tiene que existir z, pues sin él vale la misma contradicción de P63.

Si \(p\ne q\), al no haber arista pj, z ha de ver a ambos por la triangulación. Es imposible. Un padre no ve a p, un grado seis que ve a p es hijo y no toca a j, y grados mayores no quedan bajos al ganar a \(x_i\). Luego \(p=q\). Tampoco puede z ser vecino de p, pues sus cinco plazas en J están ya ocupadas por U e i,j. Entonces z ve a j, por la necesidad de triangular \(x_i z\). Como j no ve a otro padre ni a hijos, z está en D, y perdió dos vecinos de \(T_i\). No puede ver a c y d porque formaría una clique con j,c,d. Digamos pues que ve a c e i.

Así c,z son una segunda pareja de D que ve a ambos hijos. Da otros dos testigos en \(L_3\) que omiten c,z y ven a d, pues d también queda de grado cuatro tras quitar cualquiera de los dos triángulos con c,z. Son distintos entre sí y de los primeros dos, que omitían a d. Los cuatro ven a p, que sólo tiene tres vecinos en L. Esto demuestra la afirmación.

### Cálculo

Como en P64 tomamos los vectores de contactos con P de los miembros de B y Z. Ahora \(c_i=2\) en S, \(c_i=5\) en los demás. Se aplican las mismas reglas de marcas de P64, pues U no marca y un miembro de B con tres padres requiere compañero de B por P23. En particular con dos padres no puede haber tres marcas en un grupo y una en el otro. Eso daría al retirar ambos padres una arista con al menos dos puntas en un lado y una en el otro, prohibida ya por P64. Las cantidades \(\ell_i,f_i,\ell,f,K\) son las de P64 y \(g'=\sum_{i\notin S} f_i\). De U hacia los elegidos caben a lo sumo \(\min(8,3g')\) incidencias por las plazas en M. Así
\[
 |D|=m-2-2t+|Z|-\ell,\qquad
 m\ge 2+2t-|Z|+\ell+\max(0,5f-K-\min(8,3g')).\tag{20}
\]
El [cálculo](pruebas/p65.py) y [su registro](datos/p65.txt) dan

| t | Listas de contactos con padres | Mínimo del lado derecho de (20) |
|---|---:|---:|
| 0 | 1 | 38 |
| 1 | 11 | 35 |
| 2 | 177 | 36 |
| 3 | 3533 | 36 |

Siempre \(m>28\), contradicción. Quedan solamente \((0,0),(1,0),(1,1)\) salvo invertir alas.


## P66. Restricciones simultáneas para \((1,1)\) sin \(K_4\)

P65 refuerza a dos la cota de padres de cada grado siete en el complemento de cualquier máximo de \(m-3\) vértices. En efecto tres padres dan un compañero por P23, y al retirar dos de ellos queda una arista baja con esas dos puntas en una misma ala.

Sean L,M los dos restos de P58 de tamaño \(m-2\), S las tres puntas y \(R=S+u+v\). Denotemos \(X=L_3\cup M_3\). Cada miembro de X ve un centro y al menos dos puntas por P58. Los dos centros ven dos en L y dos en M cada uno, luego \(|X|\le8\). Aplicando P1 a \(R+X\) se tiene
\[
 e(X)+\sum_{x\in X}(d_R(x)-3)\le1 . \tag{21}
\]
Dos miembros de lados opuestos con tres contactos en R son adyacentes si y sólo si ven centros distintos y omiten puntas distintas. Con un centro común, comparten otra punta y habría una clique de cuatro si se vieran entre sí. Con centros distintos e iguales puntas, las dos puntas junto con los centros y los dos miembros formarían un core de seis si se vieran. Si las dos elecciones difieren, supongamos que x de L omite k e y de M omite j, con \(x\sim u,\ y\sim v\). En \(L+R-j\) la arista xu es baja, mientras que y es de grado tres en el exterior \(M+j\). Como no ve a u tiene que ver a x.

Cada \(z\in L_4\) ve al menos dos de R. En efecto en cada \(L+R-s,\ s\in S\) necesita al menos uno, así que si sólo ve a uno, ha de ser un centro c. En los tres marcos zc es una arista baja, y sólo el otro vecino de c en L puede triangularla. Este vecino w ha de ser bajo en los tres, así que no toca a S, pues tocar a los tres y a c sería demasiado. Pero entonces s no cubre zw. Lo mismo vale en M. En particular en \(V-M\) los padres distintos de S pertenecen a \(L_5\) y no tocan a R. Hay exactamente uno más que el número de grados siete más el doble del de grados ocho, por P2 con \(D=4\).

### Los hijos sin marcas

Sea \(x\in L_3\) con tres contactos u,i,j en R y \(S=\{i,j,k\}\). Pongamos \(T=L-x,\ C=R+x,\ J=V-T\). Todos los grados tres de T ven al menos tres de C, por la cota para \(L_4\) y (21). En J, x y k son padres, u tiene grado siete y ve a ambos. Los de grado seis de C son i,j,v, y los tres están marcados por u en el sentido de P63. Los otros padres son los de M que no ven a x.

Se sigue cumpliendo que cada miembro de D, la capa seis sin padre, ve a lo sumo un hijo sin marca. En efecto si no, por P63 tenemos dos hijos sin marca a,b con dos vecinos comunes adyacentes c,d en D. Para todo \(e\in W=N(c)\cap N(d)\cap J_6\), al quitar el triángulo \(e,c,d\) queda mínimo cuatro por la independencia de los padres respecto de c,d y la prohibición de \(K_4\). Como en P63 se obtiene un testigo \(x_e\in T_3\) que omite el triángulo y ve todos los demás de W, así como al padre de e si lo tiene. En \(H_e=J-e-c-d+x_e\) tanto \(x_e\) como todos los demás miembros de W son bajos.

Si hubiese \(e\in W-\{a,b\}\), el testigo \(x_e\) vería a a,b y a tres de C, agotando sus plazas. Para triangular las aristas con a,b, independientes por ser hijos sin marca, los terceros no pueden ser los hijos i,j,v, ni u de grado siete. Deben ser padres de C. Sólo el padre de e pudo perder un vecino, ya que c,d están en D, así que a,b,e son hermanos de padre p. En \(J-p\), c,d de grado seis comparten esos tres padres. Pero en el máximo \(T+p\) de tamaño \(m-2\), p tiene grado tres y omite ambos centros, contra P43.

Así \(W=\{a,b\}\). El testigo \(x_a\) ve a tres de C y a b. Los únicos posibles bajos de C entre sus vecinos en \(H_a\) son el padre de a si pertenece a C. En efecto los grados seis de C no ven a a y no pueden tocar a c y d a la vez. A partir de aquí se aplica la prueba de P65. Si el padre de a no es de C faltaría la oreja. Si lo es, sólo cabe un tercer vecino bajo z además de ese padre y de b. Por triangulación ambos hijos tienen el mismo padre, y z no puede ser hijo de ese padre porque tendría que ver a c y d, contra la descripción de W. Tiene que ver a b y pertenecer a D, y haber perdido a a y a uno de c,d. La segunda pareja produce cuatro testigos distintos en T adyacentes al mismo padre. Este sólo tiene tres vecinos en T, contradicción.

Estas restricciones se entienden en cada orientación que tenga un x de la forma indicada, que existe al menos en una de ellas por (21). No excluyen aún esta distribución.


## P67. Contacto con parejas en \((1,1)\)

Se mantienen las hipótesis de P66. Si \(z\in L_4\) ve exactamente dos de R, o bien ve u,v, o bien ve dos puntas. Si viera un centro c y una punta s, en \(L+R-s\) habría que triangular la arista baja zc. El tercero no vería a s por la prohibición de \(K_4\), y sería por tanto un padre en \(L+R\) vecino de c. Los únicos posibles son los de \(S-s\), a los que z no ve. Lo mismo se aplica en M.

Sean c,d adyacentes de grado seis en \(L+R\) que ven dos puntas p,q de S. Todo \(y\in M_3\) ve a c o d. En efecto si no, P41 obliga a y a ver a p,q. El marco opuesto con \(M+p+q+c+d\) de P7 tiene bajos a p,q,c,d,y. Las aristas yp,yq necesitan dos soportes distintos \(z_p,z_q\in M_4\), pues \(M_3\) es independiente y los soportes ven a un solo miembro de la cuaterna, respectivamente p y q. Tampoco se ven entre sí, pues retirar a y y a ambos soportes costaría ocho aristas en M, menos de nueve. Sea r la tercera punta.

Si y ve a las tres puntas, \(R+y\) es máximo y por tanto \(z_p,z_q\) sólo ven dos de R contando que ambos ven a y, luego ven a r por el primer párrafo. En \(M+R-p\) hace falta triangular la arista baja \(z_p r\). El tercero debería ver a p ya que p es grado tres exterior y no ve a r. Pero los tres vecinos de r en M son y y los dos soportes, y tanto y como \(z_q\) son altos en este marco.

Si y omite a r, por P1 aplicado a \(R+y+z_p+z_q\) al menos un soporte, digamos \(z_p\), ve sólo dos de R y por ello ve a r. En \(M+R-p\) y y \(z_p\) son vecinos bajos sin vecino común entre los cuatro añadidos. Su tercero debe ser el último vecino w de y en M. No puede ver a p porque \(\{p,w,y,z_p\}\) sería una clique. Como w es bajo y ve a y, sólo es posible que tenga grado cinco en M y no vea a R, por P66. En \(M+R-q\) la arista baja yw exige entonces que w vea a \(z_q\), pues \(z_p\) es alto. Al quitar a y y sus tres vecinos en M se pierden a lo sumo \(3+4+4+5-5=11\) aristas, imposible en un máximo. 

En particular, dos grados tres de lados opuestos con tres contactos en R y centros distintos ven necesariamente puntas diferentes y son adyacentes. De ver ambos p,q, el de L y su centro serían una pareja c,d de la regla anterior, incumplida por el de M según (21).


## P68. Tres padres implican un compañero común sin \(K_4\)

Sea Y un máximo de \(m-2\), \(J=V-Y,\ P=J_5\). Dados dos padres distintos p,q, el conjunto \(C_{pq}\) de sus vecinos comunes en \(J_6\) induce un bosque de caminos sin aislados, posiblemente vacío. En \(J-p\), cada arista baja qw con \(w\in C_{pq}\) necesita un tercero que también pertenece a \(C_{pq}\), por independencia de P. P22 aplicado al enlace de q da el bosque. Un grado tres o mayor en ese enlace daría una arista de tres triángulos bajos contra P65. Además si dos vecinos de p en \(J_6\) son adyacentes, tienen otro padre común, pues un tercer bajo de su triángulo en \(J-p\) no puede ser también vecino de p por la prohibición de \(K_4\).

Un vértice w de \(J_6\) tiene a lo sumo tres padres. Con cuatro o más, los compañeros exigidos por cada pareja serían a lo sumo dos. Alguno habría de ver a todos los padres, porque si no, se puede escoger una pareja que ninguno cubre. Con cuatro padres comunes, al quitar uno habría tres triángulos bajos sobre la arista de los compañeros, imposible.

**Afirmación.** Si w tiene tres padres p,q,r, tiene un compañero de grado seis que ve a los tres.

Supongamos que no. Sus demás vecinos son a,b,c de grado seis que ven respectivamente los pares pq,pr,qr. Los tres son independientes, pues cada pareja comparte con w un padre. En \(J-p\) el triángulo bajo wqa necesita una oreja por P58. Ninguna puede tocar a w, ya que r no toca a q ni a a, b tampoco, y c no es bajo. Queda una oreja l sobre qa, de grado seis en J y vecina de p. Por rotación de las letras hay también orejas d,e para b,c respectivamente, con los mismos dos padres que el vecino correspondiente.

Ninguna de l,d,e ve al tercero de p,q,r. En efecto si l viera a r tendríamos la rueda de E52.1 con parejas p,q y w,l, y centro a. En el ala \(J-\{p,q,w,l,a\}\), r tendría grado tres y vería a w,l pero a ninguno de p,q,a, contra E52.1, que no requiere unicidad. Por tanto l,d,e son distintas. Quedan determinados los cinco vecinos en J de cada padre entre p,q,r. Por ejemplo los de p son w,a,b,l,d.

### Si un grado tres de Y omite a un padre

Sea \(x\in Y_3\), que existe por P58. Ve al menos dos de p,q,r. En efecto al considerar \(J+x\), complemento de un máximo de \(m-3\), w tiene grado seis si x no lo ve y siete si lo ve. En el primer caso puede conservar a lo sumo un padre por P23. En el segundo caso ya tiene el padre x y puede conservar a lo sumo uno de los anteriores por P66.

Supongamos que x omite a p y ve a q,r. Si ve a w, no ve a a,b por la prohibición de \(K_4\). En \(J-p+x\), complemento de otro máximo de \(m-2\), a,b son padres y w es de grado seis. No tiene compañero para ese par entre x,q,r,c, contradicción.

Si x omite a w, en \(J-p\) debe cubrir wa y wb, por lo que ve también a a,b. Afirmamos que ve a c. De lo contrario en \(J'=J-p+x\), w y x serían padres y c,q,r vecinos de w de grado seis. Las aristas cq y cr requieren cada una un segundo padre común de sus extremos. Para cq sólo cabe l, según la lista de vecinos de q. En efecto x no ve a c, a pasa a grado seis y e no baja de seis. Para cr sólo cabe d. Pero c agotaría sus seis vecinos en q,r,w,e,l,d. Por tanto en el J original c y l, dos vecinos adyacentes de q de grado seis, no tendrían otro padre común, imposible. Este último argumento también prueba directamente que c no puede ver a la vez a l y d.

Así x ve a q,r,a,b,c y a nadie más en J. En \(J-p\), la arista qa del triángulo wqa está en la situación \((1,1)\) con las tres puntas w,l,x, pues l es bajo e interior y x es exterior de grado tres. Los restos de P58 son
\[
 Y-x+p,\qquad M=J-\{p,q,w,a,l\}.
\]
En M hay algún grado tres, que por P58 debe ver al menos dos puntas y un centro. Los únicos que ven a w o a x son r,b,c, y de éstos sólo c toca algún centro, q. Luego c tiene grado tres en M, lo cual exige la arista cl porque c ve a q,w pero no a p,a. Aplicado a rb en vez de qa el mismo argumento exige cd. Acabamos de excluir esa combinación.

### Si todos los grados tres de Y ven los tres padres

Queda que cada \(x\in Y_3\) ve a p,q,r. La rueda sobre p,q,w,l,a obliga por E52.1 a ver a uno de w,l,a. Lo mismo vale en las otras dos ruedas. Como sólo quedan dos contactos en J aparte de p,q,r, necesariamente x ve a w. Por tanto no ve a a,b,c, y podemos elegir las letras de modo que omita a l.

Por P7 están los marcos opuestos
\[
 H=Y+p+q+w+a,\qquad H'=Y+p+q+l+a.
\]
En el segundo x es bajo y ve a p,q. Para triangular esas dos aristas necesita dos vecinos distintos \(z_p,z_q\) de grado cuatro en Y que entre los cuatro añadidos ven únicamente a p y q respectivamente. En efecto los grados tres de Y son independientes. No se ven \(z_p,z_q\), pues retirar a x y a ambos costaría sólo ocho aristas. Tampoco ven a w por la prohibición de \(K_4\), ya que x ve a w y a p,q.

En H, \(p z_p\) es una arista baja con x alto. Debe triangularse con el tercer vecino \(t_p\) de p en Y. El exterior l, de grado tres, ha de cubrir \(z_p t_p\), luego \(t_p\) ve a l. Como todo \(Y_3\) ve a p,q,w, el bajo \(t_p\) de H tiene grado cuatro en Y. Es alto en \(H'\). Vale lo mismo para q.

En \(H'\) hace falta una oreja para \(p,x,z_p\). No puede tocar a p, cuyos otros vecinos son a,l y el alto \(t_p\). Por tanto debe ver a x y a \(z_p\), y sólo cabe el tercer vecino de x en Y. Por simetría éste ve asimismo a \(z_q\). Como es bajo, en Y tiene grado a lo sumo cinco. Quitar a x y sus tres vecinos en Y cuesta a lo sumo \(3+4+4+5-5=11\) aristas, contra el mínimo doce de P58. Esto prueba la afirmación.


### Unicidad

De hecho para cada terna de padres hay cero o dos vecinos comunes de grado seis, y en el segundo caso son adyacentes. Un w con dos compañeros v,z daría en \(J-p\) un ciclo \(v,q,z,r,v\) en el enlace bajo de w, imposible por P22. Y dos parejas disjuntas con los mismos tres padres formarían con ellos un core de siete vértices.


## P69. Dos ternas con dos padres comunes

En la situación sin \(K_4\) de P68, sean \(S=\{i,j,k\}, S'=\{i,j,l\}\) dos ternas distintas con parejas respectivas u,v y a,b en \(J=V-Y\). Estas parejas son disjuntas porque ningún grado seis tiene cuatro padres. Se tiene
\[
 e(\{u,v\},\{a,b\})=0 .
\]

En efecto, sean \(R=S+u+v,\ R'=S'+a+b,\ D=R\cup R'\), y llamemos \(M=J-R,\ M'=J-R'\). Ambos son máximos de tamaño \(m-2\). Por P65 cada terna corresponde al caso \((1,1)\) de P58. Si \(u\sim a\), no puede haber otra arista entre parejas. Ningún miembro puede tocar a los dos de enfrente porque ve a i, y dos aristas independientes harían que a y b fueran grados tres adyacentes de M. Así a es de grado tres en M con contactos u,i,j en R, y u de grado tres en \(M'\) con contactos a,i,j en \(R'\).

Todo \(x\in Y_3\) ve a uno de u,v y a uno de a,b por P58. Debe ver a u o a a por P67 aplicado a la pareja u,a con padres i,j. No puede ver a ambos porque ve al menos uno de i,j, de modo que podemos nombrar los vértices para que vea a u,b. En la segunda terna, los grados tres opuestos x,u son vecinos. Por (21) y P66, x es ordinario allí y no ve a los dos i,j. Luego en cada terna ve al menos dos puntas y sólo una de las comunes. Ve en total a u,b,k,l y a uno de i,j.

Se sigue que \(D+x\) es máximo de orden nueve, con \(15+5=20\) aristas. No hay un segundo grado tres de Y porque añadiría al menos cuatro aristas. Sea z un grado tres de \(Y-x\), necesariamente de grado cuatro en Y y vecino de x. Como debe ver al menos dos de R y dos de \(R'\) por P66, y a lo sumo dos de D por la cota de densidad, ve precisamente a i,j. En \(Y+R\) es de grado seis con padres i,j, así que tiene un compañero w de grado seis adyacente a él y a los dos padres por P68. Está en Y porque z omite ambos centros, y es distinto de x. Como \(D+x+z\) es máximo, w no ve a ningún otro miembro de D. Ahora a es un grado tres de M que omite a z,w, contra P67. Queda probada la exclusión.


## P70. Exclusión de toda la rama sin \(K_4\)

Se parte de P58, P65 y las consecuencias elementales siguientes. Esta prueba no utiliza P69 ni la clasificación de compañeros de tres padres de P68. Sigue siendo necesario el descarte de \((2,0)\) de P65. Escribamos \(n=2m+1\), con \(13\le m\le28\), y supongamos que no hay clique de cuatro. Por P58 y regularidad
\[
 f(t)=3t-7+\max\{0,2(t-m)-1\}\qquad (4\le t\le n-4). \tag{22}
\]

### Reglas para cortes conocidos

Sea Y un máximo de \(m-r\) vértices con \(r\ge1\) y \(|Y|\ge5\). Tiene mínimo tres, es 3-degenerado y \(J=V-Y\) tiene mínimo cinco. Sean \(P=J_5,\ F=J_6\).

* Para \(r=1\), cada arista entre padres está en uno o dos triángulos de padres. Cada triángulo de padres tiene una oreja en P. Cada \(y\in Y_3\) cubre todas las aristas entre padres, y para cada triángulo ve exactamente dos de sus miembros. Los miembros omitidos por dos grados tres distintos han de ser distintos. Son P16, P58 y P65, pues una arista de tres triángulos o dos omisiones idénticas darían dos puntas en una misma ala.
* Para \(r\ge2\), P es independiente. Para \(r\ge3\), cada miembro de F tiene a lo sumo un padre y cada grado siete a lo sumo dos. En \(r=3\) se usan P23 y la observación inicial de P66. Para \(r\ge4\), añadir a Y un vértice de grado seis con dos padres y esos padres, o un grado siete con tres padres y esos padres, excedería (22). La misma cuenta prueba las afirmaciones de independencia y la del grado seis en \(r=3\).
* En \(r=2\), si \(i\in F\) ve a dos padres distintos p,q, tiene un compañero de F vecino suyo y de ambos. Al retirar p, la arista baja iq necesita un tercero. También si \(i,j\in F\) son adyacentes y comparten padre, deben compartir un segundo, pues el tercero del triángulo que requiere ij al retirar el primer padre no puede formar una clique de cuatro con los tres. Además cualquier \(y\in Y_3\) omite como máximo a un padre de i. Al pasar a \(J+y\), i queda de grado seis si no ve a y, o bien de grado siete con un padre ya en y. Se aplica el punto anterior a \(Y-y\). En este uso \(r=2\) deja a \(Y-y\) de tamaño \(m-3\).

### Datos determinados y desigualdades

Por P6 y P11 hay un triángulo de tres vértices con tres contactos cada uno en ambas alas, que son máximos de tamaño \(m-1\). El cálculo toma esta raíz única. En cada paso tenemos
\[
 V=L_0\sqcup C\sqcup L_1,\qquad |L_z|=m-a_z,\qquad
 |C|=a_0+a_1+1 .
\]
Los restos \(L_z\) son máximos y se conocen \(G[C]\) y los números \(d_z(v)=|N(v)\cap L_z|\) para \(v\in C\). Se parte de \(a_0=a_1=1\). El cálculo termina con error si se supera \(a_z=8\) o si hay una asignación que pasa los filtros con \(|C|=11\). Así cada resto tiene tamaño al menos cinco y al retirarle un grado tres aún se conserva la fórmula de máximo, incluso cuando sólo se prueba la posibilidad de esa retirada. Se prueban las condiciones para todo \(S\subseteq C\), escribiendo
\[
 E_z(S)=e(S)+\sum_{v\in S}(d_z(v)-3),\quad b(u)=\max(0,2u-1).
\]
Por (22),
\[
 e(S)\le 3|S|-7\quad(|S|\ge4),\qquad E_z(S)\le b(|S|-a_z). \tag{23}
\]
Si \(r=a_z-|S|\ge1\) y \(E_z(S)=0\), se aplican las reglas anteriores a \(Y=L_z+S\). De Y se conocen los grados internos de S y de J los de \(C-S\). Por eso se pueden comprobar todas las reglas para los vértices conocidos y pedir testigos cuando falten.

### Existencia de una ampliación obligatoria

Una demanda en el lado z pide que exista \(x\in (L_z)_3\) con una condición sobre sus vecinos de C. Siempre hay una demanda sin condición en cada lado.

1. Si Y es un máximo de orden \(m-r\) con \(r\ge1\) y no hay grados tres visibles en S, un grado tres de Y está en \(L_z\) y evita S.
2. En general si \(L_z+S\) es 3-degenerado, retiremos sólo miembros de S de grado a lo sumo tres, manteniendo fijo \(L_z\), hasta no poder continuar. Si queda un resto no vacío W de S, un grado tres de \(L_z\) debe evitar W, aplicando degeneración a \(L_z+W\). Usamos este paso si \(r\ge0\) y \(E_z(S)=0\), por P1, o si \(E_{1-z}(C-S)>0\). En este último caso el lado opuesto excede el máximo de aristas de P15 para un 3-degenerado de ese tamaño, que por (23) es mayor que m. Por tanto contiene un core.
3. En \(r=1\), cuando falte un tercero para una arista baja en \(C-S\) o una oreja para un triángulo bajo allí, se necesita un vértice de \(L_{1-z}\) con grado cinco en J y al menos dos contactos determinados en \(C-S\). Por el mínimo tres del resto será de grado tres en él y tocará en \(C-S\) exactamente a los dos extremos o a dos de los tres miembros del triángulo, respectivamente.
4. En \(r=2\), cuando falte el compañero de dos padres y un centro debe tener grado seis en J y los tres contactos prescritos, luego da una demanda análoga con tres contactos. Si dos centros adyacentes sólo tienen un padre común visible, se necesita otro de grado cinco con dos contactos prescritos.

### Comprobación exhaustiva de cada demanda

Para una demanda en el lado z se recorren los posibles conjuntos \(Q=N(x)\cap C\), con \(2\le |Q|\le5\). En efecto x tiene tres vecinos en \(L_z\) y a lo sumo tres en \(L_{1-z}\) por (22) aplicado a la ampliación de ese máximo. Se exige \(d_z(v)>0\) para \(v\in Q\), la condición de la demanda y las reglas de los cortes conocidos donde x adquiría un grado relevante, ahora calculado como \(3+|Q\cap S|\) si se encuentra en el lado con S. En particular, si en un corte x es un grado tres del máximo se exige su cubierta y la no repetición de su omisión. Si es un nuevo padre las restricciones de adyacencia y multiplicidad se comprueban donde correspondan.

Se vuelven a aplicar (23) para \(S+x\) y para \(L_{1-z}+S+x\), sabiendo que x ve \(5-|Q|\) en \(L_{1-z}\). La prueba de una familia de cotas \(|Q\cap S|\le B(S)\) se implementa calculando primero los mínimos de B sobre superconjuntos. Equivale a exigir
\[
 |W|\le\min_{S\supseteq W} B(S)\qquad(W\subseteq Q).
\]
La necesidad es inmediata y la suficiencia resulta de poner \(W=Q\cap S\). En la primera familia sólo intervienen conjuntos \(S+x\) de al menos cuatro vértices. En este cálculo auxiliar \(|C|+1\le12\le m\) y cada resto tras una retirada aún tiene al menos cuatro vértices.

Si una demanda no admite Q, se excluye el estado. En otro caso se toma una con el menor número de opciones y se continúa en **todas** ellas. En cada ampliación se mueve x de \(L_z\) a C, se descuentan las incidencias usadas y se registra su fila. El resto anterior pierde exactamente tres aristas y sigue siendo máximo. No se presupone que los distintos testigos pedidos sean diferentes ni que las dos alas tengan un orden de eliminación fijado por adelantado. Si existiera un contraejemplo, una de las ramas de cada demanda elegida correspondería a él.

### Registro

El verificador [pruebas/joint70.cpp](pruebas/joint70.cpp) no usa límites de tiempo o nodos ni reduce por simetrías. Compilar con C++20. El [registro](datos/joint70.txt) contiene las siguientes cantidades.

| Tamaño de C | Estados examinados | Estados con ampliaciones |
|---|---:|---:|
| 3 | 1 | 1 |
| 4 | 3 | 3 |
| 5 | 9 | 9 |
| 6 | 75 | 75 |
| 7 | 537 | 525 |
| 8 | 5643 | 4125 |
| 9 | 21393 | 5388 |
| 10 | 22248 | 1758 |
| 11 | 13926 | 0 |

No se llega a ninguno de los dos fallos. Por inducción desde las hojas hasta la raíz, no hay contraejemplo sin \(K_4\). El cálculo trata configuraciones parciales necesarias y todos los órdenes de esta rama a la vez. No aporta todavía un descarte de los casos que sí contienen \(K_4\).


## P71. Una cota de anchura para el último saturado

Esta sección sólo usa \(h=1\) y las reducciones anteriores a P58. Si t es el último tamaño saturado de P46, escribimos \(a=m-t,\ T\) un máximo de ese tamaño, \(J=V-T,\ N=m+a+1\). Entonces \(e(J)=3N+2a-5\). Sea \(r\) el mínimo cardinal de un conjunto no vacío de exceso \(\psi\ge0\) en J. Para todo \(P\subseteq J\) no vacío que deja resto 3-degenerado,
\[
 e(P)\le3|P|+2a-4-2r\qquad (|P|\le N-r+1). \tag{24}
\]
En efecto, al ampliar P por el orden de eliminación se añaden al menos tres aristas por paso hasta llegar a \(N-r+1\). El complemento S en J tiene tamaño \(r-1\ge1\), luego \(5|S|-e(J)+e(J-S)=\psi(S)\le-1\), como se necesitaba.

En particular si \(2r\le N\) y \(B_j=\max_{|S|=j}\psi(S)\), entonces \(B_r\le1,\ B_{r+1}=B_r+2\). En efecto para un máximo de tamaño r se aplica (24) por P46, y (16) da \((r-1)B_r\le2a-4\), usando \(B_{r-1}\le-1\). Como \(r\ge a+1\), queda \(B_r\le1\). En el paso siguiente el incremento es al menos dos por la primera eliminación, y (16) da \(r(B_{r+1}-B_r)\le 3r+2a-1-2r+B_r\le3r-2\). Si \(B_r=1\) los vértices de un máximo de tamaño \(r+1\) con \(d=w+2\) allí son independientes, pues borrar dos adyacentes perdería tres de exceso dejando cero en tamaño \(r-1\).

Si \(2r>N\), el intervalo de (24) no garantiza ambos tamaños, y no hacemos esa inferencia. En general promediar en tamaño \(u=N-r+1\) da
\[
 (3N+2a-5)u(u-1)\le N(N-1)(3u+2a-4-2r),
\]
pues la cuenta anterior para ese tamaño no necesita degeneración del complemento.


## P72. Dos centros y seis puntas independientes, ahora admitiendo \(K_4\)

Vale en toda la rama impar de P40, con \(h=0\) o 1. Consideremos una terna baja con centros u,v y alas de P11. Sea S un conjunto independiente formado por la tercera punta de la terna y por a y b vértices de grado tres de las dos alas que ven a u,v. No se exige que S sea maximal. Sea \(s=a+b+1\), y sean L,M los dos restos y \(R=S+u+v\). Como en P58 se tiene
\[
 |L|=m-1-a,\quad |M|=m-1-b,\quad e(R)=2s+1,\quad a,b\le3.
\]
Cada punta tiene tres vecinos en L y tres en M. Los centros tienen \(3-a\) en L y \(3-b\) en M. Los dos restos son máximos y se puede redistribuir S arbitrariamente en cantidades \(a,b,1\), conservando el marco mínimo. Se aplican P21 y P54 al quitar hasta tres grados tres, y se usa que los complementos de máximos de \(m-1\) tienen mínimo cinco.

Si \(a,b\ge1\), todo \(x\in L_3\) que omite a los centros ve al menos \(b+3\) de S. El mínimo cinco exige al menos \(b+2\) al trasladar b puntas al ala contraria. Si viese justo esa cantidad, añadir a L las \(a-1\) que omite da un máximo de \(m-2\). En su complemento u,v son adyacentes de grado seis con \(b+2\ge3\) padres comunes, contra P43 aplicada a x. Si ve un solo centro necesita al menos \(b+1\) puntas por el mismo mínimo cinco. Cuando ve a los dos no se aplica ninguna de esas cotas.

**Afirmación.** Siempre \(s\le5\). Con \(a=b=3\) no hay contactos de los centros con L, luego un \(x\in L_3\) necesitaría seis puntas, imposible. Queda el caso \(a=3,b=2\), salvo invertir alas.

Los grados tres de L ven exactamente cinco de las seis puntas. Dos de esos vértices tendrían cuatro puntas comunes y con ellas y los centros formarían un core de ocho, prohibido por masa. Sea x el único grado tres y z uno en \(L-x\). Es de grado cuatro en L y ve a x. Necesita al menos tres de S por el mínimo cinco de los marcos al variar las dos puntas que se trasladan al otro lado. Por tanto aporta al menos cuatro aristas a \(R+x\).

Un \(y\in M_3\) ve a algún centro, pues de lo contrario necesitaría seis puntas. Los dos centros tienen sólo una plaza cada uno en M. Si y ve a ambos y omite S se obtiene el caso \((3,3)\), pues podemos incorporarlo a S. Así y aporta al menos tres aristas a R y si sólo ve un centro aporta al menos cinco.

Sea t de grado tres en \(M-y\). Si ya era de grado tres en M, ve un único centro y al menos cuatro puntas. En caso contrario ve a y y era de grado cuatro en M. No puede ver a los dos centros y si viera a uno, podría trasladarse a la otra ala a todas las puntas que ve, pues serían a lo sumo tres. En ese marco t quedaría bajo unido sólo a su centro entre los vértices centrales. La arista necesita un tercero bajo, pero t es el único vecino del centro en M. Así t omite a ambos centros y debe ver al menos cuatro puntas. En todos los casos aporta al menos cinco aristas a \(R+y\).

Ahora \(R+x+z+y+t\) tiene doce vértices y al menos
\[
 13+5+4+3+5=30
\]
aristas. Sólo cabe la igualdad por P1. En particular z ve exactamente tres de S. Traslademos dos de ellas al ala contraria. En el marco de L la arista de z con la tercera es baja. Su tercero bajo w pertenece a L, tiene grado cuatro allí porque x es alto, y ha de ver también a las dos puntas trasladadas porque ambas deben cubrir la arista entre w y la punta retenida y S es independiente. Así w aporta cuatro aristas más, dando al menos 34 en trece vértices, contra \(f(13)\le33\).


## P73. Las cinco puntas en el caso impar saturado

**Ámbito.** Supongamos \(n=2m+1,\ 13\le m\le30,\ h=0\). En P72 se tiene entonces \(s\le4\).

Por P72 bastan las configuraciones \((a,b)=(3,1),(2,2)\). Aplicamos la inducción sobre ampliaciones de P70, pero hay una clique de cuatro y se prescinde de todas las reglas que requieren su ausencia. El estado inicial tiene siete vértices marcados, los dos centros adyacentes y las cinco puntas independientes, cada una de las cuales ve a los dos centros. En los restos \(L_0,L_1\) los centros tienen \(3-a,3-b\) vecinos y las puntas tres y tres. Se inicia con \(a_0=1+a,\ a_1=1+b\).

Por P1 y \(h=0\), ahora para \(3\le t\le n-3\) se tiene
\[
 f(t)=3t-6+\max(0,2(t-m)-1).
\]
Los restos son máximos y \(|C|=a_0+a_1+1\) como en P70. Se excluye un core visible de orden a lo sumo diez por masa. Se aplican (23) con 6 en lugar de 7 para \(S\subseteq C\), y la misma cota para \(E_z\). Al probar un candidato x, para \(S+x\) con \(|S|\ge2\) se añade a la cota \(b(|S|+1-13)\), pues se puede alcanzar orden catorce con \(m=13\). El cálculo exige \(|C|\le13,\ a_z\le9\), de manera que al probar retirar un grado tres aún se aplica la fórmula hasta en el menor resto posible.

Las reglas de los máximos \(Y=L_z+S,\ r=a_z-|S|\ge1,\ E_z(S)=0\), con \(J=V-Y,\ P=J_5,\ F=J_6\), quedan así.

* Si \(r=1\), cada arista de P debe estar en un triángulo de P por P16 y para cada vértice de P sus vecinos en P inducen un bosque por P22. Todo grado tres de Y cubre todas las aristas de P. Se permite que vea tres miembros del mismo triángulo.
* Si \(r\ge2\), P es independiente. En \(r=2\), todo vértice de F con dos padres tiene un compañero de F adyacente a él y a esos padres, por el argumento del primer compañero de P70. Para dos vértices adyacentes de F con padres comunes, se exigen las reglas de P41 y P43. A lo sumo cinco padres comunes, y todo \(y\in Y_3\) que vea sólo un centro omite a lo sumo un padre común. Si omite ambos centros debe ver a todos los padres comunes y éstos son a lo sumo dos. Estas condiciones necesarias se aplican también a subconjuntos visibles.
* Si \(r\ge3\), cada vértice de F ve a lo sumo un padre. Para tres padres de un vértice de grado siete se exige un vecino suyo de grado siete que vea a los tres. Es P23 para \(r=3\). En \(r\ge4\) la terna inicial ya es imposible agregándola con su vecino a Y, pues aportaría trece aristas por cuatro vértices.

Se mantienen las demandas de grado tres y pelado de P70. Si falta un vértice para triangular una arista baja, hacen falta exactamente los dos contactos de la arista en \(C-S\). Si en \(r=2\) falta un compañero para un par de padres y su vecino en F, hacen falta esos tres contactos. Para el compañero de grado siete en \(r=3\) hacen falta los cuatro contactos. En efecto, el resto tiene mínimo tres y los contactos pedidos ya alcanzan el grado total en J. No se piden orejas ni segundos padres.

Para cada demanda se ensayan todas las máscaras posibles de P70. Se omite la máscara formada por los dos centros solos. Un testigo con esa máscara era grado tres en el resto original, pues no ve a ninguno de los vértices retirados. Sería una sexta punta independiente contra P72. El orden de elección de demandas favorece el lado con \(a_z<5\), sin eliminar opciones del lado elegido.

[Verificador](pruebas/joint73.cpp) y [salida](datos/joint73.txt). Con C++20 y pila de 64 MiB se ejecuta una vez con argumentos 3 1 y otra con 2 2. Cada casilla muestra los estados examinados y los que aún requieren una ampliación.

| \(|C|\) | (3,1) | (2,2) |
|---|---:|---:|
| 7 | 1 / 1 | 1 / 1 |
| 8 | 6 / 6 | 56 / 56 |
| 9 | 290 / 265 | 2016 / 1035 |
| 10 | 17345 / 4075 | 53275 / 3935 |
| 11 | 48230 / 1800 | 39340 / 140 |
| 12 | 14200 / 800 | 140 / 0 |
| 13 | 980 / 0 | 0 / 0 |

No se alcanza el fallo por tamaño, ni hay un superviviente. Esto excluye los dos casos de cinco puntas en el ámbito indicado.


## P74. Componentes de cliques en la capa seis de P44

Supongamos \(n=2m,\ m\ge14,\ h=0\). Sean T un máximo de \(m-3\) y \(J=V-T\). Consideremos la gráfica cuyas entidades son las cliques de cuatro en \(J_6\), con adyacencia por triángulo común. Escribamos R para la unión de las cliques de cualquier componente y \(r=|R|\). Entonces
\[
 5\le r\le 8 .
\]
Además para todo \(y\in T_3\) el conjunto \(D=N_R(y)\) tiene dos o tres miembros, ve al menos dos vértices de cada clique en el sentido de intersección, y es conexo. Si hay un y con \(|D|=2\), entonces esos dos vértices están en todas las cliques y \(r\le7\). Para \(r=8\) cada D induce un triángulo.

En efecto P44 da el límite inferior y la regla de los dos contactos de y con cada clique. Recorremos las cliques por adyacencia desde una primera, parando al reunir nueve vértices si se alcanza ese tamaño. Cada vértice nuevo ve un triángulo anterior y no más de tres vértices anteriores, por P1. Así el conjunto reunido es un 3-árbol con \(3r-6\) aristas, escribiendo provisionalmente r para el tamaño alcanzado. P1 con y da \(d=|D|\le3\). En cada paso de construcción el triángulo compartido contiene un miembro de D, luego D es conexo. El resto induce un bosque porque en cada paso un vértice nuevo de fuera de D tiene como máximo un predecesor también de fuera de D. Por tanto
\[
 6d\ge 2e(D)+e(D,R-D)
 \ge 3r-6+(d-1)-(r-d-1)=2r+2d-6.
\]
Da \(r\le2d+3\). Si D es un par, sus dos vértices están en todas las cliques. Si D induce un camino de longitud dos, su centro está en todas, pues toda clique incluye una arista de D. En ambos casos hay un vértice adyacente a todos los demás de R y \(r\le7\). Si D induce un triángulo, la cota anterior mejora en uno, luego \(r\le8\). Nunca se llega a nueve.

### Contactos con una retirada arbitraria

Para \(Q\subseteq T\) con \(T-Q\) saturado de tamaño al menos tres, y cualquier subconjunto saturado \(R\subseteq J_6\) de tamaño \(r\ge4\), \(r\le m\), se cumple
\[
 e(Q,R)\ge 2\min\{|Q|,r-3\}.
\]
En efecto \(e(J)=3|J|\) y \(e(J-R)=3|J-R|-6\). Además \(e(Q)+e(Q,J)=5|Q|\), por regularidad y las dos saturaciones. Aplicando P1 a \((J-R)+Q\) resulta la desigualdad. Si \(R,R'\) son dos tales saturados disjuntos y \(k=|Q|\le\min(r-3,r'-3,m-r-r')\), obtenemos por P1 en \(R+R'+Q\)
\[
 e(R,R')+k+e(Q)\le6.
\]
En particular, entre dos cliques disjuntas de cuatro en \(J_6\) hay como máximo cinco aristas, al usar \(Q=\{y\}\) con \(y\in T_3\).

## P75. Una componente de dos cliques obliga a un padre

Bajo las hipótesis de P74, si una componente tiene exactamente dos cliques, la unión R de éstas consta de un triángulo \(c,d,e\) y dos puntas no adyacentes \(i,j\) completas a él. El máximo \(J-R\) de orden \(m-2\) tiene un único vértice de grado tres. Es de grado cinco en J y ve a las dos puntas.

Tomemos cualquier x de grado tres en \(J-R\). Tiene a lo sumo tres vecinos en R por P1 en \(R+x\). Como \(\delta(J)\ge5\), ve dos o tres. Si ve dos, no pueden estar en una misma clique W porque en \(J-W\) sería de grado tres y tendría que cubrir las seis aristas de W por P16. Por tanto ve a las dos puntas. No hay dos x de esta clase porque i, de grado seis en J, tiene a lo sumo un vecino de grado cinco allí.

Supongamos que ve tres. En tal caso \(x\in J_6\). No puede ver un triángulo de R por la hipótesis de componente. Permutando las letras, ve a \(i,j,c\).

**Los triángulos \(C_i=\{c,i,x\}\) y \(C_j=\{c,j,x\}\) no se extienden a cliques en \(J_6\).** Si un z completa el primero, z está fuera de \(R+x\). No ve a d ni e porque formaría otra clique con c,i y uno de ellos. Tampoco ve a j, pues ya ve tres de \(R+x\) que es saturado. El vértice c tiene ahora sus seis vecinos en J. Por P44 la clique \(c,i,x,z\) tiene una compañera. Si ésta incluye c, el cuarto vértice sólo puede ser d,e o j. Ninguno ve a otros dos de \(i,x,z\). Así la compañera es \(i,x,z,t\), necesariamente con t fuera de \(R+x+z\). Es disjunta de \(c,d,e,j\) y las unen al menos seis aristas, tres desde i, dos desde x y una desde z. Contradice P74. El caso del otro triángulo es simétrico.

**Cambio de máximo.** Para cualquier triángulo C de \(J_6\), tanto \(T+C\) como \(J-C\) son máximos de tamaño m. Si \(J-C\) tiene un grado tres w, su retirada deja un máximo de \(m-1\). Entonces \(T+C+w\) tiene mínimo cinco. Como los tres de C tenían grado cuatro en \(T+C\), w debe ver a los tres, luego es de grado seis en J. Por tanto si C no se extiende, \(J-C\) es un core y \(T+C\) es 3-degenerado. Existe \(y\in T_3\) que omite C, pues sólo los de T pueden ser de grado tres en \(T+C\). El complemento de \(T+C-y\) tiene mínimo cinco, luego y ve a todo vértice de grado cuatro en \(J-C\).

Aplicando esto a \(C_i\) obtenemos \(y_i\in T_3\) que ve a d,e,j y omite a c,i,x. El segundo triángulo da \(y_j\in T_3\) que ve a d,e,i y omite a c,j,x. Son distintos e independientes por saturación de T.

Ahora \(T'=J-R-x\) es un máximo de \(m-3\), pues se quitó un grado tres al máximo \(J-R\). En \(J'=V-T'=T+R+x\) los cuatro \(d,e,j,y_i\) forman una clique de grado seis. Cualquier compañera suya debe contener a d o a e. Los vecinos de d y e fuera de la clique son c,i y \(y_j\), ya que ambos tenían sólo dos vecinos en T. Pero c tiene grado siete en \(J'\), i omite a j y \(y_i\), e \(y_j\) omite también a ambos. Ninguno completa un triángulo de la clique. Esto contradice P44 en \(J'\) y prueba la afirmación.

En particular, cuando J es 6-regular, cada componente de cliques tiene entre seis y ocho vértices, si hay alguna. Además, bajo \(\mathcal U_0\) de P56, cada pareja exige que haya un padre en J, por lo que J no puede ser 6-regular si contiene una clique de cuatro.


## P76. Exclusión de la clique de P44 bajo unicidad

Seguimos en orden par. Bajo la hipótesis \(\mathcal U_0\) de P56 de que cada máximo de \(m-1\) tiene un único grado tres, para **todo** máximo de \(m-3\) la capa de grado seis de su complemento carece de cliques de cuatro.

Tomamos la pareja de P56 y P75. Las letras son las de la observación final de A51, cuya primera parte se detalla. Sean \(R=\{c,d,e,i,j\}\) con centros c,d,e y puntas i,j, y p el padre de P75. Sean \(A=T,\ B=J-R-p\). Ambos son máximos de tamaño \(m-3\). En R todos tienen dos vecinos en A y dos en B, pues las puntas ven a p y los centros no. El padre p ve a i,j y tiene tres vecinos en cada ala. Así la pareja está en la capa seis de los dos complementos, y P56 muestra que constituye una componente en ambos. Por P75 todo grado tres de A y de B ve a p, pues en \(A+p\) y en \(B+p\) el único grado tres es p.

Todo grado tres de las alas ve dos o tres miembros de R por P74. Si uno de cada ala viera tres, con \(R+p\) darían al menos \(11+4+4=19\) aristas en ocho vértices. Podemos elegir por tanto \(x\in B_3\) con dos contactos en R. Son dos centros c,d, por P44. En \(J=B+R+p\) el vértice x tiene grado seis.

El triángulo \(Q=\{c,d,x\}\) no se extiende a una clique en \(J_6\). Si lo completara un vértice v, no vería a e,i ni j porque extendería la componente de R. Los vecinos de c y d en J quedarían agotados y la clique \(Q+v\) no podría tener una compañera. Ésta conservaría c o d y debería usar a uno de e,i,j, que omiten a x y a v. Aplicando el cambio de máximo de P75, existe \(y\in A_3\) que omite Q y ve a e,i,j,p, todos de grado cuatro en \(J-Q\). Así
\[
 C=R+p+x+y,\qquad |C|=8,\qquad e(C)=18.
\]

Ahora \(X=A-y+Q\) es máximo de \(m-1\), con complemento H de mínimo cinco. En H son de grado cinco y,e,i,j,p y forman una rueda con centro y y ciclo \(e,i,p,j,e\). Sea z el grado tres de X. Está en A y omite Q, pues los tres de Q tienen grado cuatro en X y \(A-y\) tiene mínimo tres. El vértice z cubre todas las aristas de la rueda y sólo puede ver a tres vértices de C por P1. Así ve a y y a una de las parejas opuestas \(e,p\) o \(i,j\), y tiene grado cuatro en A.

Tomemos un grado tres w de \(X-z\), que existe por P1 y saturación. Por \(\mathcal U_0\) es vecino de z y de grado cuatro en X. Pertenece a A pues z omite Q. Para cada uno de los dos vértices v de la pareja opuesta omitida, \(X-z+v\) es máximo con v de grado tres. Si w no viera a v, también tendría grado tres. Así w ve a la pareja opuesta completa. Como \(C+z\) es saturado, w sólo ve en él a z y a esa pareja. En particular omite a Q e y, luego tiene grado cuatro en A.

Consideremos ahora el máximo \(B+p\) de tamaño \(m-2\). En su complemento \(A+R\), i y j son padres y sus vecinos son c,d,e,y y el miembro t de \(\{z,w\}\) que ve a i,j. El otro miembro u ve a e,p y es también padre, porque tiene grado cuatro en A y sólo ve a e en R. El vértice t es de grado seis y ve a los dos padres i,u. Necesita un compañero de grado seis que lo vea a él y a esos padres, por la triangulación al quitar i de P70, válida en ambas paridades por P16. Pero c,d,e omiten a t y de \(t,u\) sólo uno ve a y. Ningún vecino de i puede ser el compañero. La contradicción demuestra la afirmación.

Así se descarta la primera alternativa de P57. En efecto el w de esa alternativa junto con \(i,u,v\) formaría una clique de cuatro de grado seis tras añadir y al complemento, lo cual se acaba de excluir.


## P77. El quinto contacto en orden par

Aportación adicional de A52. Bajo \(\mathcal U_0\) de P56, sean E máximo de tamaño \(m-2\), \(J=V-E,\ u,v\in J_6\) adyacentes con dos padres comunes distintos \(i,j\in J_5\). Todo \(y\in E_3\) ve a u o a v.

Supongamos que y omite a ambos. Por P56 ve a todos los padres. Escribamos \(T=E-y,\ Q_i=\{i,u,v\},\ Q_j=\{j,u,v\}\). En \(J+y\) los dos triángulos son de seises y ninguno se extiende por P76. Se aplica el cambio de P75 a los dos. Para cada uno existe \(z_i\in T_3\) que omite \(Q_i\) y ve a y,j, pues estos últimos bajan a cuatro al retirar \(Q_i\). Simétricamente \(z_j\in T_3\) omite \(Q_j\) y ve a y,i. Son distintos e independientes. Sean \(Z=\{z_i,z_j\}\) y r el tercer vecino de y en E. No se presupone que los testigos elegidos sean únicos.

El máximo \(X_i=T-z_i+Q_i\) de tamaño \(m-1\) tiene un único grado tres \(x_i\). Los tres de \(Q_i\) conservan grado cuatro. Por el mínimo tres de \(T-z_i\), \(x_i\in (T-z_i)_3\) y omite \(Q_i\). Además \(z_j\) tiene grado cuatro en \(X_i\) porque ve a i y omite u,v. En \(T-z_i\), \(z_j\) y \(x_i\) son grados tres distintos, luego no se ven. Se concluye que \(x_i\in(T-Z)_3\). Lo mismo vale para \(x_j\).

Si \(x_i=x_j\), omitiría \(z_i,z_j,Q_i,Q_j\) y tendría grado tres en T. Todo grado tres de T que omite \(Q_i\) ve a j, ya que retirarlo de \(T+Q_i\) deja un máximo de \(m-1\) y j tenía grado cuatro en el complemento. Imposible. Así \(x_i,x_j\) son distintos e independientes en \(T-Z\). El conjunto
\[
 D=T-Z-x_i-x_j
\]
es saturado de tamaño \(m-7\ge7\), pues las cuatro retiradas pierden tres aristas cada una.

Si \(x_i\ne r\), omite a y porque los únicos vecinos de y en T son \(z_i,z_j,r\). Entonces y es padre en el complemento del máximo \(X_i-x_i\) de tamaño \(m-2\). Por P56, todo grado tres de este máximo debe ver a y. Los únicos posibles vecinos de y allí son \(i,z_j,r\). Tanto i como \(z_j\) conservan grado cuatro, de modo que r tiene grado tres en \(X_i-x_i\). Por unicidad en \(X_i\) se cumple \(r\sim x_i\). La misma implicación vale con j.

Por independencia de \(x_i,x_j\), r no puede coincidir con uno de ellos, ya que sería vecino del otro. Por tanto r pertenece a D y ve a ambos. Pero en \(X_i-x_i\) tiene grado tres y al pasar a \(D\subseteq X_i-x_i\) pierde al menos a \(x_j\). Contradice el mínimo tres de D.

### Consecuencia local

Si en J existe una pareja u,v como en P57, por P56 hay al menos cuatro padres y todo \(y\in E_3\) los ve a todos. Sólo tiene cinco vecinos en J y debe tocar la pareja. Se deduce que hay **exactamente cuatro padres**, el resto de J es de grado seis por P2, y para cada y su único contacto fuera de los padres pertenece a todas las parejas de seises adyacentes con al menos dos padres comunes. P42 asegura que hay algún máximo E con una pareja así. Esta conclusión no prueba la imposibilidad de \(\mathcal U_0\).

## P78. Los triángulos de hijos en orden par

Bajo \(\mathcal U_0\), sean E máximo de tamaño \(m-2\), \(J=V-E,\ P=J_5\). Para cada \(i\in P\), sus vecinos de grado seis en J inducen un grafo sin triángulos.

En efecto supongamos que \(a,b,c\in J_6\) forman tal triángulo. En \(J-i\) son un triángulo bajo K y tenemos el exterior \(E+i\). Fijemos \(y\in E_3\). Ve a todos los padres por P56, por tanto a lo sumo a uno de K. Si los omite a los tres, en \(J+y\) los cuatro \(K+i\) forman una clique en la capa seis, imposible por P76 aplicado al máximo \(E-y\).

Si y ve a a, escribimos \(T=E-y,\ C=\{i,b,c\}\). Es un triángulo de grado seis en \(J+y\). Por P76 no se extiende en esa capa. Por el cambio de P75 hay \(t\in T_3\) que omite C y ve a y,a, ambos de grado cuatro en \(J+y-C\). El máximo \(X=T-t+C\) tiene tamaño \(m-1\). Sea z su grado tres. Los tres de C conservan grado cuatro, luego z pertenece a \(T-t\) y omite a C, pues \(T-t\) es máximo de orden \(m-4\). Los únicos vecinos de a en E son y,t y por tanto a no ve a z. En el complemento de \(X-z\), a es padre. Por P56 cada grado tres de \(X-z\) tiene que ver a a. Pero sus únicos vecinos ahí son los tres de C y conservan grado cuatro. Es imposible.

### Concentración de las aristas activas

En el E proporcionado por P42, fijado \(y\in E_3\), sean u su quinto contacto de P77 y \(S=N_J(u)\cap P\). Sea W el conjunto de los demás vértices de grado seis con al menos dos padres. Todos ven a u y sus padres están en S. En efecto para cualquier v de W, cada par de padres suyos necesita un compañero en J de grado seis adyacente a v, por el argumento de P42. Por P77 ese compañero debe ser u. Asimismo cada par de padres de S es visto por algún v de W. Tenemos
\[
 2\le |S|\le4,\qquad 1\le |W|\le6-|S|.
\]
Para todo \(i\in P\), toda arista baja en \(J-i\) pertenece a un triángulo bajo. Por independencia de los padres y lo ya probado, dicho triángulo lo forman otro padre j, el vértice u y un miembro de W que ve a i,j. Esto describe todos los triángulos bajos y todas las aristas bajas de estos marcos.


## P79. Imposibilidad de un diamante bajo unicidad

Bajo \(\mathcal U_0\) en orden par, para cualquier máximo T de tamaño \(m-3\) la capa de grado seis de \(J=V-T\) carece de dos triángulos con arista común.

Supongamos que en ella están \(C_i=\{i,u,v\}\) y \(C_j=\{j,u,v\}\). Por P76 las puntas i,j no se ven y ninguno de los triángulos se extiende en la capa. Por P75, \(J-C_i\) y \(J-C_j\) son cores de tamaño m. En el primero j tiene grado cuatro. Al retirarlo, el complemento \(T+C_i+j\) tiene \(3m-6+4=3m-2\) aristas sobre \(m+1\) vértices, más que las \(3m-3\) permitidas en un 3-degenerado. Contiene un core y por ello \(J-C_i-j\) es 3-degenerado. Por tanto j tiene un vecino b de grado cuatro en \(J-C_i\).

Se cumple
\[
 4\le d_{J-C_j}(b)=4+[bi]-[bj]=3+[bi].
\]
Luego b también ve a i y es de grado cuatro en ambos cores. Por el cambio de P75 existen \(z_i,z_j\in T_3\) que omiten respectivamente \(C_i,C_j\). El primero ve a j,b y el segundo a i,b. Son distintos e independientes. Por ello b tiene al menos dos vecinos en T, así que \(d_J(b)=5\) o 6.

Si \(d_J(b)=5\), b sólo ve a i de \(C_i\), y omite u,v. En el complemento del máximo \(E=T+b\) los centros u,v son de grado seis y tienen los dos padres comunes i,j. Sin embargo b es de grado tres en E, contra P77.

Si \(d_J(b)=6\), los únicos vecinos de b en T son \(z_i,z_j\). En el máximo \(X=T-z_i+C_i\) los tres miembros de \(C_i\) son de grado cuatro, al igual que \(z_j\). El único grado tres x de X está en \(T-z_i\), tiene grado tres allí y omite \(C_i\). Como \(z_j\) también tiene grado tres en \(T-z_i\), no se ven. Así los tres vecinos de b en X, que son \(z_j\) y dos miembros de \(C_i\), siguen teniendo grado cuatro en \(X-x\). Pero b es padre en el complemento de ese máximo de \(m-2\). Por P56 todo grado tres de \(X-x\) debe verlo y no hay ninguno disponible. Esto excluye el diamante.

## P80. En orden par existe una base con dos grados tres

Suponemos \(\mathcal U_0\) y tomamos E, J, P, y, u, S, W de P78. Escribamos \(s=|S|,\ w=|W|,\ t=\sum_{v\in W}d_S(v)\). Ponemos
\[
 D=J-S-u-W.
\]
El conjunto D es 3-degenerado. En efecto elijamos un v de W y un padre común i de u,v. En \(J-i\) los vértices u,v son bajos adyacentes. Por P16 su retirada deja un 3-degenerado que contiene a D. Además todos los vértices de D tienen grado seis en \(J+y\). Los padres no retirados ganaron la arista hacia y y los demás de D ya tenían grado seis y omiten a y, por P77. Como \(E-y\) es máximo de \(m-3\), por P79 D no contiene diamante.

Un grafo sin diamante de cinco vértices tiene a lo sumo seis aristas. Si hay un triángulo, cada otro vértice lo toca a lo sumo una vez y queda sólo la posible arista entre los dos. Sin triángulo se usa la cota de Mantel o se considera un vértice de grado al menos tres, con vecindario independiente. Pelando D hasta los cinco últimos resulta
\[
 e(D)\le 3|D|-9.
\]
El tamaño basta porque \(|J|=m+2\ge16\) y \(s+w+1\le7\).

Por otro lado \(e(J)=3|J|-2\). Al quitar los s padres y los \(w+1\) centros se sustraen sus grados descontando al menos las \(s+w+t\) aristas internas conocidas. De aquí
\[
 3|D|-6-e(D)\le s+2w-1-t\le s-1.
\]
El límite anterior exige \(s\ge4\). Sólo cabe \(s=4\), \(t=2w\). Entonces todos los miembros de W ven exactamente dos padres y \(w\le2\). No alcanzan a cubrir las seis parejas de S, contra P78.

Queda excluida \(\mathcal U_0\). Por tanto en todo contraejemplo par hay un máximo \(X\) de \(m-1\) con al menos dos grados tres. Equivalentemente existe un máximo de \(m-3\) cuyo complemento tiene al menos dos vértices de grado cinco. En una dirección se retiran los dos grados tres independientes, y en la otra se añaden los dos grados cinco independientes por P1. Esta consecuencia no presupone que el marco de X tenga aristas bajas.


## P81. Ruedas y diamantes sin suponer unicidad

Sea T máximo de tamaño \(m-3\) en cualquier rama restante de P40 y \(J=V-T\). Para un triángulo \(C\subseteq J_6\), si el orden es impar, \(J-C\) es automáticamente un core y \(T+C\) es 3-degenerado. En efecto \(T+C\) es un máximo de m por P21 y se aplica P1. En particular no hay clique de cuatro en \(J_6\) en este caso. En orden par las mismas dos conclusiones sobre el corte valen si C no se extiende a una clique en \(J_6\), por P75.

En ambos casos se puede elegir un \(z\in T_3\) que omite C. Al quitarlo de \(T+C\) se obtiene un máximo X de \(m-1\), luego z ve a todos los vértices de grado cuatro de \(J-C\). Además X tiene algún grado tres, todos sus grados tres están en \(T-z\) y omiten C, ya que el mínimo de \(T-z\) es tres y los de C conservan grado cuatro. Aquí se usan P1, P21, P16 y la igualdad \(h(m-5)=h\) de P54 si \(h=1\).

### La rueda

No puede haber una rueda de cinco vértices en \(J_6\) si sus cuatro triángulos con el centro no se extienden a cliques en esa capa. En particular en la rama impar no hay tal rueda.

Escribamos a para el centro y \(v_0,\dots,v_3\) para los vértices cíclicos, con índices módulo cuatro. No hay diagonales por la hipótesis. Para \(C_i=\{a,v_i,v_{i+1}\}\) elijamos el testigo \(z_i\in T_3\) anterior. Los dos vértices del ciclo ajenos a \(C_i\) pierden dos contactos cada uno, luego \(z_i\) ve a ambos. Los cuatro testigos son distintos e independientes. Cada vértice del ciclo gasta en ellos sus dos contactos con T.

Ahora usemos el máximo \(X=T-z_0+C_0\) de \(m-1\). En su complemento \(v_2v_3\) es una arista baja. Todo grado tres de X está en \(T-z_0\) y tiene grado tres allí. No puede ver a \(v_2\) ni a \(v_3\). En efecto, los únicos vecinos de éstos en \(T-z_0\) son, respectivamente, \(z_3,z_1\), que ven a \(v_1,v_0\) de \(C_0\) y por tanto no son de grado tres en X. Se contradice la cubierta de P16.

### El padre común en orden impar

En lo que sigue \(g=0\). Si en \(J_6\) los triángulos \(C_i=\{i,u,v\}, C_j=\{j,u,v\}\) comparten arista, hay un vecino común b de i,j en \(J_5\), único y no adyacente a u,v. No hay una tercera punta de grado seis sobre uv.

En efecto j es de grado cuatro en \(J-C_i\). Su retirada da un máximo de m vértices, 3-degenerado por P1. Por tanto j tiene un vecino b de grado cuatro allí. Como en P79, b ve también a i y es de grado cuatro en \(J-C_j\). Los testigos \(z_i,z_j\) ven ambos a b y son distintos, luego \(d_J(b)\le6\). Si es seis, b ve exactamente a uno de u,v junto con las dos puntas, lo que da la rueda prohibida. Si es cinco, omite ambos centros. La unicidad se sigue de P23 para i,j.

Una tercera punta de grado seis junto con i necesitaría el mismo padre b por unicidad. Entonces \(T+b\) sería un máximo de \(m-2\) con b de grado tres, cuya capa exterior tendría a u,v de grado seis con tres padres comunes, contra P43.


## P82. Cada arista de una cadena de triángulos en orden impar

En las hipótesis impares de P81, cada componente de triángulos de \(J_6\) por arista común es un triángulo o un diamante.

Basta excluir tres triángulos con vértice común u y aristas sucesivas del camino \(k,i,v,j\) en su enlace. La posibilidad de tres sobre una misma arista fue excluida en P81. La arista kj daría la rueda de P81. Las otras cuerdas se excluyen por ausencia de clique de cuatro.

Por P81 hay un padre b de i,j y un padre c de k,v. Son distintos, pues b omite a v y c omite a i. Al quitar el triángulo \(u,i,v\), los cuatro \(k,j,b,c\) quedan de grado cuatro en el core restante. El testigo \(z\in T_3\) ve a esos cuatro y omite el triángulo.

Al quitar el triángulo \(u,v,j\), los tres \(i,b,c\) quedan de grado cuatro. En particular c tiene un vecino d que también queda de grado cuatro. Se justifica como en P81, pues retirar c del core deja un máximo de m que es 3-degenerado. El vértice d no es b por independencia de los padres, ni i porque i ya tiene a b como padre, ni k porque k sólo perdió a u. Por tanto d ve al menos dos del triángulo \(u,v,j\), dado que es vecino de un padre y tiene al menos grado seis en J. El testigo \(z'\in T_3\) para ese triángulo ve a \(i,b,c,d\). Es distinto de z.

Ahora los diez vértices
\[
 u,k,i,v,j,b,c,z,z',d
\]
forman un core. El centro u ve a todo el camino, cada extremo ve a u, a su vecino del camino, a su padre y a z. Los dos interiores ven a u, a sus vecinos del camino y a su padre. Cada padre ve a sus dos hijos y a ambos testigos. Los testigos tienen ya cuatro vecinos cada uno y d ve a c, a \(z'\) y al menos a dos de \(u,v,j\). Esto contradice la cota de masa para \(n\ge27\).


## P83. No hay diamantes en la capa seis en orden impar

Supongamos \(n=2m+1\) en P40, con \(h=0\) o 1. Para cualquier máximo T de \(m-3\) no hay dos triángulos con arista común en la capa seis de \(J=V-T\).

### Siete vértices iniciales

Si los hay, conservemos la notación de P81, sin usar P82. Los dos centros u,v y las puntas i,j forman un diamante. El padre b ve a i,j y omite u,v. Los testigos \(z_i,z_j\in T_3\) son distintos e independientes. El primero ve a j,b y omite i,u,v, el segundo ve a i,b y omite j,u,v. Definamos
\[
 C=\{u,v,i,j,b,z_i,z_j\},\quad
 L_0=T-z_i-z_j,\quad L_1=J-u-v-i-j-b.
\]
El resto \(L_0\) es máximo de tamaño \(m-5\) por P54. El resto \(L_1\) es máximo de tamaño \(m-1\), pues \(e(J)=3|J|+1-h\) y quitar los cinco resta \(4\cdot6+5-7=22\) aristas. En el orden indicado de C, sus números de contactos con \(L_0\) son \(2,2,1,1,1,3,3\) y con \(L_1\) son todos tres. En particular \(z_i,z_j\) tienen exactamente dos contactos entre los cinco vértices retirados de J.

### Una cota uniforme y demandas de eliminación

En esta prueba se usa sólo el perfil de aristas y P15 una vez fijada la raíz. Escribamos
\[
 D(U)=e(U)-3|U|+6+h,\quad
 B(t)=\max(0,2t-1)+[t<-5\ \text{o}\ t>6].
\]
Por P1, P21, P54 y simetría,
\[
 D(U)\le B(|U|-m)\qquad(3\le |U|\le n-3).
\]
Esto permite una arista extra fuera de la meseta incluso cuando \(h=0\). Si \(|U|\le m\) y \(D(U)\ge0\), U es 3-degenerado. En efecto un core en U impondría por P15
\(p(U)\ge n-|U|+6+h>|U|+6+h\).
Si \(|V-U|\ge m\) y \(D(V-U)>0\), también U es 3-degenerado por P15.

Como en P70 se guarda \(G[C]\), los contactos \(d_z(v)\) desde C a \(L_z\), \(a_z=m-|L_z|\) y ahora \(F_z=D(L_z)\). Al principio \(F_0=F_1=0\). Ambos restos son 3-degenerados y \(F_z\in\{0,1\}\) en cada paso. Para \(S\subseteq C\), se conoce
\[
 D(L_z+S)=F_z+w_z(S),\qquad
 w_z(S)=e(S)+\sum_{v\in S}(d_z(v)-3).
\]
En cada estado se exige la cota B para todo \(L_z+S\), y \(e(S)\le3|S|-6\) si \(|S|\ge3\), pues los conjuntos de marcados tienen a lo sumo doce vértices y \(m\ge13\).

Si el criterio anterior da 3-degeneración de \(L_z+S\), se pelan miembros de S de grado a lo sumo tres, manteniendo fijo \(L_z\), hasta quedar W sin tales miembros. Debe haber \(x\in L_z\) con \(d_{L_z}(x)+d_W(x)\le3\), también si W es vacío. Estas son todas las demandas y se incluye \(W=\varnothing\) en cada lado.

### Todas las posibilidades de una demanda

Escribimos \(d=d_{L_z}(x),\ Q=N(x)\cap C,\ t=1-z\). Se ensayan los enteros \(2+F_z\le d\le3\) y las máscaras Q que sólo usan contactos disponibles. En efecto la nueva cantidad \(F'_z=F_z+3-d\) está entre cero y uno por la cota B. El grado hacia \(L_t\) es \(8-d-|Q|\), entre cero y \(4-F_t\) por la misma cota para \(L_t+x\).

Antes de elegir se exigen para todo \(S\subseteq C\), con \(l=|S|\), exactamente las nuevas cotas de los subconjuntos al marcar x. Son
\[
\begin{aligned}
 F_z+w_z(S)+3-d-|S\cap Q| &\le B(l-a_z-1),\\
 F_t+w_t(S)+8-d-|Q|+|S\cap Q|-3 &\le B(l+1-a_t),\\
 e(S)+|S\cap Q| &\le3l-3\quad(l\ge2).
\end{aligned}
\]
Las dos primeras corresponden a \(L_z-x+S\) y \(L_t+x+S\). El resto de cotas ya estaba comprobado. El cálculo falla si \(a_z>9\) para algún lado, de modo que incluso las pruebas de retirada usan órdenes de al menos tres. Se elige una demanda con el menor número de opciones y se recorre cada una que cumple \(d+|Q\cap W|\le3\). En toda realización real hay al menos una opción válida. Ningún argumento obliga a que los nuevos restos sigan siendo máximos.

### Verificación

El [programa](pruebas/diamond83.py) usa sólo la biblioteca estándar de Python. El [registro](datos/diamond83.txt) da, para tamaños de C de siete a once, respectivamente **1, 7, 20, 16, 2** estados. Nunca se alcanza doce ni se rebasa la cota de los restos. En las hojas alguna demanda tiene cero opciones. Esto excluye el diamante en las dos ramas impares.


## P84. Un triángulo de grado seis deja mínimo cinco en orden impar

En el ámbito impar de P83, si C es un triángulo de \(J_6\), entonces \(\delta(J-C)\ge5\).

Ya tiene mínimo cuatro por P81. Si hay un ajustado b de grado cuatro, al quitarlo queda un máximo de m que es 3-degenerado. Así todo ajustado tiene vecino ajustado. Por P83 ningún ajustado es de grado seis en J. Sólo quedan los padres de \(J_5\) con un contacto en C, y los vértices de \(J_7\) completos a C. Los padres son independientes. También son independientes entre sí los ajustados de grado siete. En efecto tomemos \(z\in T_3\) que omite C como en P81. Todos los ajustados ven a z. Los de siete no tienen otros vecinos en T. En el complemento del máximo \(X=T-z+C\) son bajos y ningún grado tres de X los toca, pues estos grados tres pertenecen a \(T-z\) y omiten C. Se aplica P16.

Por tanto algún padre p y algún grado siete t ajustados son adyacentes. Escribamos \(C=\{a,b,c\}\) con a el único vecino de p en C. Marquemos los seis vértices \(a,b,c,t,p,z\). Las aristas son las de la clique sobre \(a,b,c,t\), más ap, pt, pz y tz. Tomamos
\[
 L_0=T-z,\qquad L_1=J-C-t-p .
\]
Los restos son máximos de \(m-4,m-1\). En efecto al retirar de J los cinco vértices se pierden \(18+7+5-8=22\) aristas. Los contactos hacia \(L_0\) son \(2,2,2,0,2,3\) y hacia \(L_1\) son \(2,3,3,3,3,3\).

### Comprobación desde la raíz de seis vértices

Se usa la inducción uniforme de P83 con dos precisiones. Se admite ahora hasta trece vértices marcados, por lo que, al tantear un candidato, se permite una arista extra cuando se llega a catorce. Además, si al pelar vértices de grado a lo sumo tres del conjunto marcado queda un core de hasta diez vértices, se excluye por masa. Los restos de toda rama siguen cumpliendo \(a_z\le9\), con fallo explícito al superar la cota.

En [pruebas/joint84.cpp](pruebas/joint84.cpp), f representa \(1-F_z\) para cada lado y la tabla ex representa \(D(L_z+S)-1\). La constante H de la función surplus vale uno para representar \(B(t)-1\), con independencia del valor real de h. Son las desigualdades uniformes de P83. Al calcular las opciones se anticipan también las condiciones necesarias de un máximo de tamaño \(m-1\) o \(m-2\). Tiene mínimo tres y su complemento mínimo cinco. Para el segundo tamaño los grados cinco del complemento son independientes, y para el primero cada grado tres del máximo cubre las aristas bajas. En cada caso se aplican sólo si el test de D da cero. La prueba de una cota sobre todos los subconjuntos mediante los mínimos en superconjuntos es la de P70.

Con C++20 y pila de 64 MiB, el [registro](datos/joint84.txt) arroja los siguientes totales para ambas ramas a la vez.

| Marcados | Estados | Estados con ampliaciones |
|---|---:|---:|
| 6 | 1 | 1 |
| 7 | 1 | 1 |
| 8 | 13 | 13 |
| 9 | 177 | 71 |
| 10 | 682 | 261 |
| 11 | 1727 | 377 |
| 12 | 2898 | 564 |
| 13 | 8216 | 0 |

Ninguna hoja supera los filtros, lo que excluye todos los casos con algún ajustado.

### Consecuencia en el tamaño anterior

Sea E un máximo de \(m-2\), \(J'=V-E\). Si u,v de grado seis en \(J'\) son adyacentes y tienen un padre común i, **todo \(y\in E_3\) ve a u o v**. Si y omite ambos y omite i, en \(E+i\) sería de grado tres y no cubriría la arista baja uv. Si ve a i, para \(T=E-y\) el triángulo i,u,v tiene grado seis en \(J'+y\) y su retirada deja a y en grado cuatro, imposible.

En particular en cualquier máximo X de \(m-1\), si \(x\in X_3\), cada vecino suyo de grado cuatro en X debe cubrir todas las aristas entre los vecinos de x que son bajos en \(V-X\). Basta aplicar el resultado con \(E=X-x,\ i=x\).


## P85. A lo sumo dos puntas en toda la rama impar

Volvemos al conjunto S de P72, sin requerir maximalidad. Se excluyen
\[
 (3,1),\ (2,2),\ (2,1),\ (3,0),\ (2,0),\ (1,1)
\]
en ambas ramas \(h=0,1\) a la vez. Combinado con P72 da \(s\le2\). No hace falta usar P73.

### Datos y reglas

El estado inicial es el de P72. Los dos centros u,v están unidos entre sí y a todas las puntas, que son independientes. En la notación de P83 se inicia con \(a_0=a+1,\ a_1=b+1,\ F_0=F_1=0\). Cada centro ve \(3-a,3-b\) vecinos en los restos y cada punta tres en cada uno. Se usa íntegramente la envolvente B de P83 y su regla de demandas de pelado. Se permiten hasta quince vértices marcados, así que para un conjunto marcado de orden \(l\ge3\) se impone
\[
 e(S)\le 3l-6+\max(0,2(l-13)-1)
\]
también al probar un candidato. Se mantiene la exclusión de cores de tamaño a lo sumo diez de P84. No se presupone que los restos tras las sucesivas retiradas sean máximos.

Se incluyen además los siguientes requisitos para los máximos \(Y=L_z+S\) de tamaño \(m-r\) con \(1\le r\le4\), identificados por \(D(Y)=0\). Su mínimo es tres y el de su complemento J es cinco o más por P1 y la meseta de P54. Si S no contiene ningún grado tres de Y hay que pedir uno del resto. Sean \(P=J_5,\ F=J_6\).

* Para \(r=1\) se usan la triangulación, la cubierta y el bosque de cada vecindario en P como en P73.
* Para \(r\ge2\) P es independiente. En \(r=2\), cada v de F que ve dos padres necesita el compañero de F de P42. Si dos centros de F son adyacentes y tienen un padre común, cada grado tres de Y ve al menos uno de ellos por P84. Si sólo ve uno, omite a lo sumo un padre común por P41. Hay como máximo cinco padres comunes.
* Para \(r\ge3\) cada miembro de F tiene a lo sumo un padre y para tres padres de un vértice de grado siete se exige el compañero de P23, como en P73. Para \(r=3\) se impone además P84 a cada triángulo de F.

Si falta un testigo en J para triangular o acompañar, se aplica una demanda a \(L_{1-z}\). El testigo tiene grado total en J igual a 5, 6 o 7 y se le exigen respectivamente los dos, tres o cuatro contactos indicados. Así en su propio resto tiene grado **a lo sumo** tres. No se le atribuye grado tres exacto. Los candidatos tienen los dos posibles grados propios de P83 cuando corresponda. Se comprueba también la posibilidad de tener un grado tres de Y y las reglas aplicables a las incidencias visibles de los candidatos. Como en P83 se ensayan todas las opciones de la demanda escogida.

Para las dos raíces de cinco puntas se usa P72 para descartar una sexta. Para \((2,1)\) no hace falta el descarte de una punta más. Para \((3,0)\) se usa la exclusión previa de cinco y para las dos de tres puntas la exclusión previa de cuatro. Concretamente, si el candidato tiene grado tres en el resto y su máscara es sólo \(\{u,v\}\), no ve a ninguno de los ya retirados ni a las puntas. Era de grado tres en el ala inicial, y añadirlo al conjunto independiente da precisamente una punta más.

### Reducción de simetría y registros

En cada estado se agrupan centros entre sí o puntas iniciales entre sí cuando sus números de contactos a ambos restos coinciden y sus vecindarios entre los marcados son idénticos salvo, eventualmente, el otro miembro del par. La transposición correspondiente preserva el estado. De dos opciones ya admisibles para la **misma** demanda y de igual grado propio, si sólo difieren por esas permutaciones de filas, basta conservar una. En efecto los dos estados hijos son isomorfos respetando los restos y distinguiendo los centros y el conjunto de puntas iniciales. La exclusión de un hijo es una afirmación sobre sus datos y no depende del motivo de la demanda anterior. No se necesita que la transposición sea automorfismo de un grafo completo.

En [pruebas/joint85.cpp](pruebas/joint85.cpp) se usa la misma convención que en P84, y se prioriza el lado con \(a_z<7\) o, para \((2,2)\), \(a_z<6\). Se compila con C++20 y se ejecuta con la pareja de enteros de cada fila como argumentos y una pila de 64 MiB. El [registro](datos/joint85.txt) da estos recuentos.

| Pareja | Estados examinados | Mayor tamaño de C alcanzado |
|---|---:|---:|
| (3,1) | 1502 | 13 |
| (2,2) | 609 | 12 |
| (2,1) | 11196 | 13 |
| (3,0) | 32128 | 14 |
| (2,0) | 118365 | 14 |
| (1,1) | 148097 | 14 |

En cada fila se agota el árbol sin llegar a quince vértices ni a \(a_z>9\). En particular, para cualquier máximo de \(m-2\), dos vértices adyacentes de grado seis en su complemento tienen a lo sumo dos padres comunes. Con tres, la construcción de P43 proporciona las tres puntas de \((1,1)\).


## P86. El caso impar

En las ramas impares de P40 elegimos E, i,j,u,v por P42. Los centros u,v son adyacentes de grado seis en \(J=V-E\) y tienen dos padres comunes i,j. Se obtiene la configuración \((1,0)\) de P72. En detalle, en el complemento de \(E+i\) son bajos u,v,j y forman un triángulo. Los restos \(E,\ J-i-j-u-v\) son máximos de tamaños \(m-2,m-1\). Los centros tienen dos contactos en el primero y tres en el segundo. Cada punta tiene tres en cada uno.

Se aplica exactamente el procedimiento de P85 a esta raíz. Por P85 se excluye una tercera punta independiente, de cualquier ala. En particular para cada máximo de \(m-2\), dos centros adyacentes de grado seis del complemento tienen a lo sumo dos padres comunes. Ésta es la única nueva restricción interna del cálculo. Se priorizan las demandas del lado con \(a_z<7\) y se comprueban todas las opciones salvo la reducción por transposiciones de P85.

El [verificador sin límite de nodos](pruebas/joint86.cpp), con C++20, pila de 64 MiB y sin argumentos, recorre los siguientes estados. Véanse el [cálculo inicial](datos/profile93.txt) y su [reproducción](datos/joint86.txt).

| Marcados | Estados | Estados con ampliaciones |
|---|---:|---:|
| 4 | 1 | 1 |
| 5 | 3 | 3 |
| 6 | 22 | 20 |
| 7 | 200 | 119 |
| 8 | 1793 | 906 |
| 9 | 9699 | 4308 |
| 10 | 57659 | 16110 |
| 11 | 188567 | 28768 |
| 12 | 262322 | 8225 |
| 13 | 132978 | 1142 |
| 14 | 25330 | 0 |

Los 678574 estados se agotan sin alcanzar los límites de tamaño. Esta prueba, auditada en A54–A56, contradice P42 en la rama impar de P40. No utiliza bisección como objetivo.


## P87. No hay un conjunto saturado de seis vértices en la capa seis en orden par

A partir de aquí nos situamos en la rama par de P40, \(n=2m,\ m\ge14,\ h=k=0\). Sean T un máximo de \(m-3\) y \(J=V-T\). Afirmamos que ningún \(R\subseteq J_6\) de tamaño seis induce doce aristas.

**Raíces.** De existir, R es 3-degenerado por masa y saturado por P1. Al retirar un grado tres quedan cinco vértices y nueve aristas, un \(K_5\) menos la arista 34, con centros 0,1,2. Los tres vecinos del sexto son, salvo permutaciones de centros y de puntas, 012, 013 o 034. Como \(e(J)=3|J|\), al retirar R se pierden \(36-12=24\) aristas. Los restos \(L_0=T,L_1=J-R\) son máximos de \(m-3\), ambos 3-degenerados. Cada v de R tiene dos contactos en el primero y \(6-d_R(v)\) en el segundo.

### Inducción par para P87–P90

Es la variante en orden par de P83–P85. Se conservan el grafo marcado C de tamaño b, los restos 3-degenerados \(L_z\) de tamaños \(m-a_z\), sus déficits \(f_z=3|L_z|-6-e(L_z)\in\{0,1\}\) y los contactos \(d_z(v)\) desde C. Para cada \(S\subseteq C\) aplicamos P1 a \(L_z+S\) y al propio S,
\[
 E_z(S)=-f_z+e(S)+\sum_{v\in S}(d_z(v)-3)\le B(|S|-a_z),
 \qquad B(t)=\max(0,2t),
\]
\[
 e(S)\le 3|S|-6+B(|S|-14)\qquad (|S|\ge3).
\]
La última cota es uniforme para \(m\ge14\). Un core visible de hasta once vértices se descarta por masa. Si \(|S|<a_z,\ E_z(S)=0\), o si \(E_{1-z}(C-S)>0\), el conjunto \(L_z+S\) es 3-degenerado. En el primer caso se usa P1 y en el segundo la densidad fuerza un core en el complemento. Pelamos sucesivamente en S los vértices de grado a lo sumo tres en \(L_z+S\), dejando el resto W de S. Se necesita un x del lado z con \(d_{L_z}(x)+d_W(x)\le3\). Se incluye siempre la demanda de W vacío en cada lado.

Además, en cada máximo expuesto \(Y=L_z+S\) de orden \(m-r\), \(1\le r\le4\), escribimos \(J'=V-Y\).
* \(Y\) tiene mínimo tres y algún grado tres, \(J'\) tiene mínimo cinco.
* Para \(r=1\) se usan triángulos y cubiertas de P16. Para \(r\ge2\) los grados cinco de \(J'\) son independientes.
* Para \(r=2\), cada grado seis con dos vecinos de grado cinco necesita un compañero de grado seis adyacente a él y a los dos. Esto resulta de P16 al añadir uno de los padres a Y. Se imponen las reglas de P41 para un par adyacente de grados seis y sus padres comunes visibles. Para \(r=3,4\) cada grado seis ve a lo sumo un padre y cada triple de padres de un grado siete requiere un vecino de grado siete que vea a los tres, por P23 y P29.
* Un testigo que falta dentro de C se reclama del resto correspondiente con su grado prescrito hacia ese resto y la parte marcada de su lado, y con los vecinos obligatorios en C.

Para cada demanda se enumeran las opciones \((z,d,Q)\) de un vértice x en \(L_z\) con \(d=d_{L_z}(x)\) y \(Q=N_C(x)\). En todas las demandas \(3-f_z\le d\le3\). El límite superior para un testigo exterior de grado cinco, seis o siete se sigue de requerirle, respectivamente, al menos dos, tres o cuatro vecinos marcados de su lado. El inferior se sigue de P1 en \(L_z-x\). Además \(0\le 8-d-|Q|\le3+f_{1-z}\), por P1 en el otro resto con x añadido, luego Q no es vacío. Exigimos capacidad en cada contacto, las desigualdades anteriores para S con x añadido en el lado opuesto y en el marcado, y los tests necesarios de las reglas ya expuestas. Se pueden usar mínimos en superconjuntos como en P70. Se escoge una demanda, se ensayan todas sus opciones y se traslada x desde el resto a C, con \(a_z\) aumentado en uno y \(f_z\) en \(d-3\), y actualización exacta de las incidencias. Son lícitas las transposiciones de gemelos de P85 dentro de las filas iniciales si conservan ambos recuentos de contactos. Sólo se identifica una opción con otra que ya satisfizo la misma demanda.

El programa falla sin concluir si llega a una rama viva con b igual a 15 o si un \(a_z\) supera nueve. Incluso al tantear una nueva opción los restos tienen al menos cuatro vértices. Estos límites no se usan como exclusiones.

**Cálculo.** [pruebas/joint87.cpp](pruebas/joint87.cpp), compilado con C++20 y pila de 64 MiB, se ejecuta con el argumento 1, 2 o 3. El [registro](datos/joint87.txt) coincide exactamente con [el primer ensayo](datos/profile94.txt). Los números de nodos desde b igual a seis son

| Vecinos | Nodos por tamaño, hasta el último no vacío |
|---|---|
| 012 | 1, 5, 58, 854, 3532, 7645, 12791, 949 |
| 013 | 1, 8, 151, 2497, 15170, 24402, 15247, 2498 |
| 034 | 1, 12, 210, 4138, 29275, 87823, 96230, 35002, 4884, 8 |

Los tres árboles se agotan.


## P88. No hay cliques de cuatro ni diamantes en la capa seis en orden par

Mantenemos el ámbito de P87. El argumento parte de la [reducción estructural](ESTRUCTURA89.md) desde «Componentes de dos cliques». P87 permite prescindir de la hipótesis adicional sobre el número de padres.

### Dos cliques

Toda componente de P74 que contenga una clique tiene dos cliques por P44 y P87. En efecto, si reuniese seis vértices, los seis primeros formarían un conjunto saturado por el modo de adición de P74. Por P75 hay un \(R=\{c,d,e,i,j\}\) que es una clique salvo ij y un padre p que ve i,j y omite c,d,e. Sean \(A=T,\ B=J-R-p\). Ambos son máximos de \(m-3\) y cada miembro de R tiene dos vecinos en A y dos en B. El padre p tiene tres vecinos en cada ala. Así R también es una componente de dos cliques en la capa seis de \(V-B\).

Por P75 todo grado tres de A y B ve a p, pues en \(A+p,B+p\) el único grado tres es p. Por P74 cada grado tres de cada ala tiene dos o tres contactos en R. Si se diesen tres contactos desde un grado tres de cada ala, con \(R+p\) habría al menos 19 aristas en ocho vértices. Podemos elegir por tanto \(x\in B_3\) con dos contactos en R, permutando las alas si es preciso. Por P44 son dos centros, digamos c,d. En J tiene grado seis.

El triángulo \(Q=\{c,d,x\}\) no se extiende a una clique en \(J_6\). Si lo completara v, éste no vería a e,i ni j por P87, pues crearía una tercera clique de la componente. Con x,v se agotan los vecinos de c,d en J. La compañera de \(Q+v\) exigida por P44 conservaría c o d y requeriría por tanto uno de e,i,j, que omiten tanto x como v. Por el cambio de máximo de P75 existe \(y\in A_3\) que omite Q y ve a e,i,j,p, todos de grado cuatro en \(J-Q\).

La raíz pair marca \(c,d,e,i,j,p,x,y\). Los restos \(A-y,B-x\) son máximos de \(m-4\). Sus contactos en ese orden son
\[
 (2,2,1,1,1,2,2,3),\quad (1,1,2,2,2,2,3,1).
\]
La exclusión de esta raíz, detallada abajo, termina el caso de las cliques. Por P44 excluye también cualquier clique de cuatro de grados cinco en el complemento de un máximo de \(m-1\).

### Dos triángulos con arista común

Si \(C\subseteq J_6\) es un triángulo, \(J-C\) es un core por P75, ahora sin excepción. Al retirar de él cualquier ajustado j, el resto es 3-degenerado. En efecto su complemento \(T+C+j\) tiene tamaño \(m+1\) y \(3(m+1)-5\) aristas, exceso uno. Así j tiene un vecino ajustado antes de su retirada.

Supongamos que \(C_i=\{u,v,i\}, C_j=\{u,v,j\}\) son triángulos de \(J_6\). La punta j es ajustada en \(J-C_i\). Su vecino ajustado b debe ver a i, pues de lo contrario tendría grado tres en \(J-C_j\). Es ajustado en ambos. Los testigos \(z_i,z_j\) de P75 son distintos e independientes en \(T_3\), ven ambos a b y respectivamente a j e i. Entonces \(d_J(b)\le6\). Si es seis, ve a uno de u,v junto con las puntas y forma la rueda prohibida por P81, ahora aplicable en par. Por tanto b es de grado cinco y omite u,v.

La raíz diamond marca \(u,v,i,j,b,z_i,z_j\). El resto \(T-z_i-z_j\) es máximo de \(m-5\). El otro, \(J-u-v-i-j-b\), tiene tamaño \(m-2\), es 3-degenerado por lo anterior y tiene déficit uno, pues la retirada resta \(24+5-7=22\) aristas. Los contactos son
\[
 (2,2,1,1,1,3,3),\quad (3,3,3,3,3,3,3).
\]

### Cálculo para ambas raíces

[pruebas/joint88.py](pruebas/joint88.py) usa sólo densidad y pelado de P87, sin reducción de simetría. Al considerar un candidato x desde \(L_z\) contrasta también \(E_z(S)+3-d-|S\cap Q|\le B(|S|-1-a_z)\) por P1 en \((L_z-x)+S\). Se detiene sin concluir antes de usar un estado con 14 marcados o \(a_z\ge10\). En [datos/joint88.txt](datos/joint88.txt) se agotan respectivamente 1, 2, 7, 4 nodos de tamaños 8 a 11 y 1, 4, 7, 5, 1 de tamaños 7 a 11. Esto excluye las dos raíces.

## P89. Un triángulo de grado seis deja mínimo cinco en orden par

En el ámbito de P87, cada triángulo \(D=\{a,b,c\}\subseteq J_6\) deja \(\delta(J-D)\ge5\).

De lo contrario P88 da dos ajustados adyacentes y por la exclusión de diamantes ninguno es de grado seis en J. Como en P84, los ajustados que son padres son independientes. También lo son los que tienen grado siete en J, porque su único contacto con T es el testigo z de P75 y en el complemento de \(T-z+D\) una arista entre ellos no estaría cubierta por ningún grado tres del máximo. Por tanto se obtiene la misma raíz que en P84, con una arista entre un padre p y un grado siete t ajustados.

Se marcan \(a,b,c,t,p,z\), con la clique \(a,b,c,t\) y las aristas ap, pt, pz y tz. \(L_0=T-z\) es máximo de \(m-4\). \(L_1=J-D-t-p\) es 3-degenerado por P88 y tiene déficit uno en \(m-2\) pues se pierden \(18+7+5-8=22\) aristas. Los contactos son \((2,2,2,0,2,3)\) y \((2,3,3,3,3,3)\).

[pruebas/joint89.cpp](pruebas/joint89.cpp) aplica P87 con la desigualdad adicional de P88 para cada candidato. Para computar ésta basta, para cada \(W\subseteq Q\), tomar el máximo de \(3+E_z(S)-B(|S|-1-a_z)\) sobre los subconjuntos de \(W\cup(C-Q)\) y compararlo con \(d+|W|\). Si excede este valor es imposible, y \(W=S\cap Q\) comprueba cada S. Se imponen en todos los máximos expuestos las exclusiones de P88 para \(r=1,3\) y, para \(r=3\), la exigencia de P75 de un grado tres que omita el triángulo y vea a todos los ajustados visibles. En efecto todo grado tres que lo omita tiene esta propiedad, por el mismo cambio de máximo.

El [árbol](datos/joint89.txt) de 8699 estados se agota, con 1, 1, 4, 24, 270, 5389, 3010 nodos para cantidades de marcados de 6 a 12. Se ha reproducido sin corte de nodos. Ésta es la única raíz necesaria.

Como al final de P84, en cualquier máximo E de \(m-2\) **todo grado tres de E toca al menos uno de cada par de centros adyacentes de grado seis con padre común en \(V-E\)**. Si omite a ambos pero ve al padre, al retirarlo de E deja en el complemento un triángulo de grado seis cuya retirada lo dejaría en grado cuatro. Si omite también al padre, al añadir el padre a E no cubre la arista de los centros.


## P90. El caso par

Tomemos un contraejemplo en la rama par de P40. Entre todos los máximos E de \(m-2\) y todos los pares u,v de centros adyacentes de grado seis en \(J=V-E\), maximicemos el número s de sus vecinos comunes de grado cinco. Por P42 y los grados,
\[
 2\le s\le5.
\]
El conjunto I de esos s vecinos es independiente. Marquemos \(C=\{u,v\}\cup I\) e iniciemos \(L_0=E,\ L_1=J-C\). Por P41, \(J-u-v\) es 3-degenerado. Por tanto también lo es \(L_1\). Como \(e(J)=3|J|-2\), al quitar C se pierden
\[
 12+5s-(1+2s)=11+3s
\]
aristas. Los restos tienen tamaños \(m-2,m-s\) y déficits \(0,1\), respectivamente. Los dos centros tienen dos contactos en el primero y \(5-s\) en el segundo. Los padres tienen tres contactos en cada resto. No se restringe la estructura de los restos por ninguna simetría.

### Demanda de grado bajo en uno de los dos lados

Sea S un subconjunto propio y no vacío de los marcados actuales C. Fijemos el corte
\[
 Y_0=L_0+S,\qquad Y_1=L_1+(C-S).
\]
Si todos los marcados tienen al menos cuatro vecinos de su lado, tiene que haber un vértice de \(L_0\) con a lo sumo tres vecinos en \(Y_0\), **o bien** un vértice de \(L_1\) con a lo sumo tres vecinos en \(Y_1\). En efecto, sin ninguno de los dos se tendrían los dos cores disjuntos buscados. Al ramificar sobre esta demanda se recorre la unión de las opciones de ambos restos. Es válida aun si no se sabe cuál de los dos lados es 3-degenerado. El programa la requiere cuando ambos excesos son no positivos, pues si uno es positivo se sabe ya qué lado debe ser 3-degenerado y se aplica el pelado ordinario de P87.

### Reglas que se comprueban

Se usa P87 con la prueba de candidatos de P89. Los cambios son los siguientes.

* Para cualquier máximo expuesto de tamaño \(m-r,\ r\ge1\) se conoce la saturación exacta porque \(h=0\). Las reglas de P87 se usan también para \(r>4\), en cuyo caso las independencias y la prohibición de tres padres de un grado siete se siguen directamente de P2. El código puede pedir un compañero en vez de eliminar directamente esta última configuración, lo que sigue siendo una condición necesaria.
* Para \(r=1\) no hay una clique de cuatro de grados cinco en el complemento por P88. Para \(r=2\) cada pareja de centros tiene a lo sumo s padres comunes **en cualquier máximo**, por la elección inicial. Si hay al menos un padre común, todo grado tres toca al menos un centro, por P89. Si toca uno solo, omite a lo sumo un padre común por P41. Estas condiciones necesarias también se prueban cuando el candidato expone un nuevo padre.
* Para \(r=3\) se prohíben diamantes en la capa seis. Cada triángulo de la capa seis requiere un testigo de grado tres en el máximo que omite el triángulo, y su retirada del complemento deja mínimo cinco, por P75, P88 y P89. En particular para cada candidato de grado j en el complemento se admiten a lo sumo \(j-5\) contactos con ese triángulo.
* Los gemelos de todas las filas marcadas con idénticas cantidades de contactos son intercambiables. En efecto las condiciones del estado sólo se refieren al grafo marcado, sus contactos y los dos restos. El límite s para las parejas se aplica universalmente. Ningún filtro posterior depende de reconstruir cuál era E al inicio. Dos opciones de la misma demanda sólo se identifican si proceden del mismo resto, con igual grado en éste e iguales cantidades de vecinos en cada clase de gemelos. Esas clases admiten todas las permutaciones internas.

Puede haber hasta diez unidades de diferencia entre m y el tamaño de un resto. Incluso para \(m=14\) al tantear una nueva retirada quedan al menos tres vértices. Como en P87, cualquier rama viva al alcanzar el límite de marcados da fallo explícito.

### Resultados del árbol

El [verificador](pruebas/joint90.cpp) recibe s de argumento. El [registro](datos/joint90.txt) con C++20 y pila de 64 MiB tiene cuatro árboles agotados sin límite de nodos.

| s | Estados por tamaño desde \(s+2\) | Total |
|---:|---|---:|
| 5 | 1, 5, 29, 202, 334, 33 | 604 |
| 4 | 1, 6, 96, 1055, 5324, 5618, 2093, 1082 | 15275 |
| 3 | 1, 6, 80, 1074, 11068, 40231, 33951, 14386, 3091, 19 | 103907 |
| 2 | 1, 4, 23, 230, 1941, 12259, 39223, 55426, 25377, 2086 | 136570 |

Ninguna hoja de los 256356 estados sobrevive. Por inducción ascendente ningún estado inicial representa un contraejemplo en el ámbito de P40 par. Las auditorías A57–A59 verifican el paso desde P40 y P42 hasta esta exclusión, incluidas las cuatro raíces sin simetrías en A59.


## Conclusión del teorema

P10 descarta los órdenes 16 a 26. Por P11–P40 y la tabla de [A60](AUDIT60.md), para todo orden superior un contraejemplo estaría en una de las tres filas a las que se aplica P42. La pareja que obliga a tomar P42 es imposible por P86 si el orden es impar y por P90 si es par. Esto contradice la hipótesis de que todos los 4-cores se intersecan.

Sean por tanto \(S_0,S_1\) dos 4-cores disjuntos. De las particiones con \(S_0\subseteq A\) y \(S_1\subseteq B\) elijamos una que maximice \(e(A)+e(B)\). Un vértice no anclado con \(i\le3\) vecinos propios aumentaría la suma en \(8-2i>0\) al cambiar de clase. Los anclados conservan los cuatro vecinos garantizados por su core. Las clases son no vacías y todos los vértices tienen al menos cuatro vecinos de su lado. \(\square\)

