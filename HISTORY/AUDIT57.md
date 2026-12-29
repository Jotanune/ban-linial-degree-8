## A57. Inducción par y seis vértices saturados

**VALID_WITH_SCOPE.** Auditoría independiente del certificador sobre P87 de ACTIVE_PROOF.md, versión d6f839e5d2b97dfd8c4f (prefijos SHA-256). Ámbito par de P40, \(n=2m,\ m\ge14,\ h=k=0\). Se presuponen P1, P16, P23, P41 y la cota de masa. No se presupone \(\mathcal U_0\) ni ninguna cota sobre el número de padres en el complemento de un máximo de \(m-3\).

### Raíces

Un conjunto de seis vértices no contiene core por masa y, con doce aristas, su retirada inicial en un pelado debe perder exactamente tres. En los cinco vértices restantes hay nueve. Llamamos puntas a los extremos de la única arista ausente. La terna que ve el eliminado contiene cero, una o dos de esas puntas, dando precisamente 012, 013 y 034. El J de la prueba tiene \(3|J|\) aristas. La retirada de los seis pierde \(6\cdot6-12=24\), de donde ambos restos son máximos de tamaño \(m-3\). En cada fila el contacto dos con T y \(6-d_R(v)\) con el otro resto completan el grado ocho.

### Límites y continuación

En orden par se tiene \(f(m+j)=3(m+j)-6+\max(0,2j)\) para los tamaños entre tres y \(n-3\), por P1 y simetría. Se exige \(|C|=a_0+a_1\). Un margen a lo sumo nueve deja al menos cinco vértices en cada resto y cuatro tras una tentativa. El filtro sobre los marcados también permite \(3l-6+\max(0,2(l-14))\) al tantear orden dieciséis. La masa mínima \((n+6)/3\ge34/3\) excluye todo core de orden hasta once.

El segundo programa usa \(F_z=-f_z=e(L_z)-3|L_z|+6\). Para una retirada de grado d,
\[
 F'_z=F_z+3-d,\qquad 3+F_z\le d\le3,\qquad 0\le 8-d-|Q|\le3-F_{1-z}.
\]
En particular \(Q\ne\varnothing\), y el grado dos sólo es posible en un resto de déficit uno. La parte de A54 relativa a las tablas de intersección se aplica con \(B(j)=\max(0,2j)\) y el umbral 14. Es suficiente exigir
\[
 d+|Q\cap S|\ge\max\{E_z(S)+3-B(|S|-1-a_z),\
 E_{1-z}(C-S)+5-B(|C-S|+1-a_{1-z})\}.
\]
Además se comprueba \(e(S)+|Q\cap S|\) para el nuevo marcado. El verificador original de P87 difiere la primera desigualdad del máximo al estado hijo. Es una relajación segura.

El criterio de pelado para un máximo se limita al orden **menor** que m. En orden m no se conoce de antemano cuál lado es 3-degenerado. Si el exceso opuesto es positivo, el exterior contiene un core y se justifica igualmente el pelado. Al quedar W entre los marcados, el testigo oculto debe tener \(d+|Q\cap W|\le3\). Los restos iniciales son 3-degenerados y sus subconjuntos heredan la propiedad. Se comprueba también W vacío en ambos lados.

Los máximos de orden \(m-r\) con \(1\le r\le4\) se reconocen por exceso cero. En \(r=1\) la triangulación y la cobertura proceden de P16. En \(r\ge2\) los padres son independientes. En \(r=2\) trasladar un padre exige un compañero de grado seis a su hijo con dos padres. Para una pareja adyacente de seises, P41 obliga a ver todos los padres comunes si se omiten ambos centros, y la omisión de ambos se prohíbe desde **cuatro** padres. Si sólo se ve un centro se puede omitir a lo sumo un padre común. En \(r=3,4\) un seis no puede ver dos padres y en \(r=3\) un siete que vea tres necesita el compañero de P23. En \(r=4\) los cuatro vértices aportarían trece aristas, imposible. Las demandas ocultas de grado cinco, seis y siete prescriben al menos dos, tres y cuatro contactos de su lado respectivamente, imponiendo por ello \(d\le3\).

Cada demanda se comprueba sobre todos los contactos disponibles y se toma una para continuar en todas sus opciones. Los dos programas evitan permutaciones de gemelos iniciales mediante igualdad de ambas columnas y de los vecinos salvo el par. En este contraste el segundo permite intercambiar cualquier par de gemelos iniciales, pues no usa su etiqueta para imponer condiciones posteriores. El primero separa las etiquetas 0,1 de las demás, lo que deja más ramas. Las dos reducciones se aplican sólo a opciones ya válidas para una misma demanda y de igual grado propio.

### Registros

[Código original](pruebas/joint87.cpp) b5165f63fe293d7a916c y [registro](datos/joint87.txt) 06807b1b717423de45df. [Segundo código](pruebas/audit87.cpp) c8b283a5c6bdd1707b6e y [registro](datos/audit87.txt) ad381b3988bc158a6e87.

~~~sh
g++ -std=c++20 -O3 -march=native -Wall -Wextra -Wpedantic pruebas/audit87.cpp -o datos/audit87.bin
for i in 1 2 3
do
    datos/audit87.bin 87 "$i" || exit 1
done
~~~

| Terna | Nodos originales | Nodos independientes | Mayor tamaño independiente | Mayor margen |
|---|---:|---:|---:|---:|
| 012 | 25835 | 11355 | 13 | 7 |
| 013 | 59974 | 59974 | 13 | 7 |
| 034 | 257583 | 129222 | 15 | 8 |

Reproduje el registro original sin diferencias con C++20 y pila de 64 MiB. En 034 se visitan cuatro nodos independientes de tamaño quince, todos rechazados por las condiciones antes del corte. Ningún árbol termina por margen, presupuesto ni superviviente. Se excluyen así los seis vértices de P87.

## A58. Cliques, diamantes y triángulos con cuatro exterior en la capa seis

**VALID_WITH_SCOPE.** Mismo revisor, versión y ámbito par. P88 y P89 se verifican bajo P44, P74–P75, P81 en su versión corregida y P87. Contrasté ESTRUCTURA89.md 64e4ee0f3da6fe03b005 desde «Componentes de dos cliques». La hipótesis adicional de aquel documento se sustituye por P87.

### Dos cliques

Si existe una clique de seises, tiene compañera por P44. Una tercera no cabe en la misma unión de cinco, que tiene exactamente una arista ausente, y la primera ampliación a seis violaría P87. Con los nombres de P88, A y B son máximos de \(m-3\) por P75, y p tiene tres vecinos en cada uno. Los centros tienen cuatro contactos en R. Las puntas tienen tres y además ven a p. Todos tienen dos contactos en cada ala. Por tanto también en \(V-B\) las dos cliques son de seises y P87 las mantiene en una componente de dos. La unicidad del grado tres p en \(A+p\) y \(B+p\) viene de P75. Esto permite la reducción de A51 sin la hipótesis \(\mathcal U_0\).

Un grado tres por ala con tres contactos en R aportaría ocho aristas a \(R+p\), que ya tiene once. Por tanto se orientan las alas para elegir x en B con exactamente dos contactos en R. Son dos centros c,d y x ve a p. Un cuarto v que completase c,d,x en seises no podría tocar e,i,j porque formaría otra clique con una cara de R. Los contactos de c,d quedarían agotados. Faltaría entonces la compañera que debe conservar a c o d, ya que cada candidato e,i,j omite a x y v. El testigo y de P75 ve a e,i,j,p y omite a c,d,x. Las columnas en \(A-y,B-x\) son \((2,2,1,1,1,2,2,3)\), \((1,1,2,2,2,2,3,1)\). Ambos déficits son cero.

### Diamante

Excluidas las cliques, al retirar un triángulo de seises D queda un core máximo de m. Si se retira de él un cuatro j, el exterior tiene \(3m-2\) aristas en \(m+1\) vértices, luego el resto debe ser 3-degenerado. Así j tenía un vecino ajustado b. Para dos triángulos con arista común y puntas i,j, el mínimo cuatro en el otro core obliga a b a ver también a i. Los dos testigos en T son distintos por sus contactos con las puntas y ambos ven a b. Si b fuese de grado seis formaría la rueda descartada por P81. Para esta última exclusión se usa que los testigos ya tocan un vértice del triángulo trasladado, como en A54. Queda el padre de grado cinco con contactos i,j y sin contacto con los centros.

La raíz tiene las mismas dos columnas que en A54. El primer resto es máximo de \(m-5\). En J se pierden \(24+5-7=22\) aristas al quitar los cinco, dejando \(3(m-2)-7\). El segundo resto es 3-degenerado como subconjunto del exterior 3-degenerado tras quitar el triángulo y j. Se usa déficit uno, no cero.

### Triángulo con ajustado

Todo ajustado necesita un vecino ajustado por el cálculo precedente. Un seis ajustado daría un diamante y un ocho no puede perder cuatro contactos en el triángulo. Los padres son independientes. Los sietes ajustados tienen como único contacto en T al mismo testigo z de P75. De ser adyacentes darían una arista baja no cubierta frente a \(T-z+D\). Por ello se obtiene el padre y el siete unidos de la raíz de A55. Las dos columnas son idénticas a aquéllas. La retirada pierde veintidós aristas de J, de modo que el segundo resto tiene de nuevo déficit uno y es 3-degenerado tras quitar un ajustado y luego el otro.

En un máximo expuesto de \(m-1\) se impide la clique baja por P44 y P88. En el de \(m-3\) la comprobación de cada triángulo de seises excluye diamantes y obliga al testigo de P75. Si no está visible, se necesita un grado tres del máximo que evite el triángulo y toque todos los ajustados visibles. En el programa original se pide grado tres hacia la parte propia más el triángulo, lo que fuerza evitar éste por el mínimo tres en la parte propia. El segundo programa lo comprueba por separado. La transformación de máximos sobre subconjuntos usada en joint89 para la retirada es exacta porque cada S se comprueba tomando \(W=S\cap Q\), y cualquier otro W que permita S satisface \(|W|\ge|S\cap Q|\).

### Ejecuciones

El programa de A57 admite los argumentos **88 pair**, **88 diamond** y **89**. En las dos primeras raíces sólo exige densidades y el pelado, sin simetrías. En la última se incluyen los filtros recién descritos, sin imponer ninguna conclusión de P89 a sus propios estados.

| Raíz | Nodos originales | Nodos independientes | Mayor margen propio | Retiradas de grado dos |
|---|---:|---:|---:|---:|
| pair | 14 | 14 | 6 | 0 |
| diamond | 18 | 18 | 9 | 0 |
| triángulo con ajustado | 8699 | 4414 | 7 | 1 |

[joint88.py](pruebas/joint88.py) 17a4de53e3a94285111f y [registro original](datos/joint88.txt) aa5e628e44ae47952228. [Segundo recorrido](datos/audit88.txt) 7506e73480bb74542708. [joint89.cpp](pruebas/joint89.cpp) 5fd6018612b71c35253e y [registro original](datos/joint89.txt) 9b141e76aae178f4e225. [Segundo recorrido](datos/audit89.txt) 6c5d69c7926022673cc5. Los dos registros originales se reprodujeron sin diferencias. En P89 el segundo recorrido permite permutar también los dos miembros gemelos del triángulo que no ven al padre. Ninguna rama termina por un límite.

Queda probado el mínimo cinco después de quitar un triángulo de seises. Para E máximo de \(m-2\), si un grado tres omite dos seises adyacentes con padre común, o bien omite al padre y no cubre la arista al transferirlo, o bien lo ve y pasa a ser un cuatro al retirar el triángulo de seises en el complemento de \(E-y\). Esto verifica el último corolario de P89. El dictamen no incluye un descarte general de la rama par.
